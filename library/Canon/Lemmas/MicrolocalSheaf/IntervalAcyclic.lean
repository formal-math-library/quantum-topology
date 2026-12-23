import Canon.Lemmas.MicrolocalSheaf.Generators
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Sheaves on the line with surjective restrictions between intervals

Such sheaves (for instance constant sheaves and their direct images from closed intervals) have no
higher cohomology on intervals. This computes the groups that enter the micro-support on `ℝ`.
-/

universe w

open CategoryTheory Limits TopologicalSpace Opposite Set Abelian

noncomputable section

namespace MicrolocalSheaf

variable {k : Type} [Ring k]

/-- Restriction of sections between open intervals of the line is surjective. -/
def IsIntervalFlasque (F : TopCat.Sheaf (ModuleCat.{0} k) (TopCat.of ℝ)) : Prop :=
  ∀ (W V : Opens (TopCat.of ℝ)) (i : W ⟶ V), (W : Set ℝ).OrdConnected →
    (V : Set ℝ).OrdConnected → Function.Surjective (F.obj.map i.op)

/-- An injective sheaf has surjective restrictions, as `k_W ⟶ k_V` is a monomorphism. -/
theorem surjective_map_of_injective {X : TopCat.{0}} (F : TopCat.Sheaf (ModuleCat.{0} k) X)
    [Injective F] {W V : Opens X} (i : W ⟶ V) : Function.Surjective (F.obj.map i.op) := by
  intro s
  refine ⟨openSheafEquiv V F
    (Injective.factorThru ((openSheafEquiv W F).symm s) ((openSheafFunctor k).map i)), ?_⟩
  rw [← openSheafEquiv_map_comp, Injective.comp_factorThru, Equiv.apply_symm_apply]

/-- The part of the sequence of sections over `V` that left exactness gives. -/
theorem exists_section_of_map_eq_zero {X : TopCat.{0}}
    {S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} k) X)} (hS : S.ShortExact) {V : Opens X}
    (t : S.X₂.obj.obj (op V)) (ht : S.g.hom.app (op V) t = 0) :
    ∃ r : S.X₁.obj.obj (op V), S.f.hom.app (op V) r = t := by
  obtain ⟨a, ha⟩ := (openSheafEquiv V S.X₂).surjective t
  have ha0 : a ≫ S.g = 0 := by
    apply (openSheafEquiv V S.X₃).injective
    rw [openSheafEquiv_comp, ha, ht]
    have := openSheafEquiv_comp V (0 : (openSheafFunctor k).obj V ⟶ S.X₂) (0 : S.X₂ ⟶ S.X₃)
    rw [Limits.comp_zero] at this
    exact (this.trans rfl).symm
  obtain ⟨r, hr⟩ := KernelFork.IsLimit.lift' hS.fIsKernel a ha0
  exact ⟨openSheafEquiv V S.X₁ r, by rw [← openSheafEquiv_comp, ← ha]; exact congrArg _ hr⟩

/-- Restricting twice is restricting once, along any inclusion. -/
theorem map_map {X : TopCat.{0}} (F : TopCat.Sheaf (ModuleCat.{0} k) X) {A B C : Opens X}
    (f : B ⟶ A) (g : C ⟶ B) (h : C ⟶ A) (x : F.obj.obj (op A)) :
    F.obj.map g.op (F.obj.map f.op x) = F.obj.map h.op x := by
  rw [Subsingleton.elim h (g ≫ f), op_comp, Functor.map_comp]
  rfl

section Lifting

variable {S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} k) (TopCat.of ℝ))}
  {U : Opens (TopCat.of ℝ)}

/-- A partial lift on an interval of a section of the quotient sheaf. -/
structure IntervalLift (s : S.X₃.obj.obj (op U)) where
  /-- The interval on which the lift is defined. -/
  dom : Opens (TopCat.of ℝ)
  le : dom ≤ U
  ordConnected : (dom : Set ℝ).OrdConnected
  /-- The lift. -/
  val : S.X₂.obj.obj (op dom)
  map_eq : S.g.hom.app (op dom) val = S.X₃.obj.map (homOfLE le).op s

variable {s : S.X₃.obj.obj (op U)}

/-- Extension of partial lifts. -/
instance : Preorder (IntervalLift s) where
  le a b := ∃ h : a.dom ≤ b.dom, S.X₂.obj.map (homOfLE h).op b.val = a.val
  le_refl a := ⟨le_rfl, by
    rw [show (homOfLE (le_refl a.dom)).op = 𝟙 _ from rfl, S.X₂.obj.map_id]; rfl⟩
  le_trans a b c h₁ h₂ := by
    obtain ⟨h₁, e₁⟩ := h₁
    obtain ⟨h₂, e₂⟩ := h₂
    exact ⟨h₁.trans h₂, by rw [← e₁, ← e₂, ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl⟩

/-- Glue compatible partial lifts whose domains form a connected union. -/
theorem exists_glue {ι : Type} (V : ι → Opens (TopCat.of ℝ)) (sf : ∀ i, S.X₂.obj.obj (op (V i)))
    (hle : ∀ i, V i ≤ U)
    (hmap : ∀ i, S.g.hom.app (op (V i)) (sf i) = S.X₃.obj.map (homOfLE (hle i)).op s)
    (hoc : ((iSup V : Opens (TopCat.of ℝ)) : Set ℝ).OrdConnected)
    (hc : TopCat.Presheaf.IsCompatible S.X₂.obj V sf) :
    ∃ m : IntervalLift s, m.dom = iSup V ∧
      ∀ i, ∃ h : V i ≤ m.dom, S.X₂.obj.map (homOfLE h).op m.val = sf i := by
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing S.X₂ V sf hc
  refine ⟨⟨iSup V, iSup_le hle, hoc, t, ?_⟩, rfl, fun i => ⟨le_iSup V i, ht i⟩⟩
  refine TopCat.Sheaf.eq_of_locally_eq' S.X₃ V (iSup V) (fun i => homOfLE (le_iSup V i)) le_rfl
    _ _ fun i => ?_
  have hn := ConcreteCategory.congr_hom (S.g.hom.naturality (homOfLE (le_iSup V i)).op) t
  simp only [ConcreteCategory.comp_apply] at hn
  rw [← hn, show S.X₂.obj.map (homOfLE (le_iSup V i)).op t = sf i from ht i, hmap i,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- A chain of partial lifts has an upper bound. -/
theorem bddAbove_of_isChain (c : Set (IntervalLift s)) (hc : IsChain (· ≤ ·) c) : BddAbove c := by
  have hdir : ∀ i j : c, (i : IntervalLift s) ≤ j ∨ (j : IntervalLift s) ≤ i := fun i j =>
    hc.total i.2 j.2
  obtain ⟨m, hm, hm'⟩ := exists_glue (s := s) (fun i : c => (i : IntervalLift s).dom)
    (fun i => (i : IntervalLift s).val) (fun i => (i : IntervalLift s).le)
    (fun i => (i : IntervalLift s).map_eq)
    (by
      rw [Opens.coe_iSup]
      constructor
      rintro a ha b hb z hz
      simp only [mem_iUnion] at ha hb ⊢
      obtain ⟨i, hi⟩ := ha
      obtain ⟨j, hj⟩ := hb
      rcases hdir i j with ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨j, (j : IntervalLift s).ordConnected.out (h hi) hj hz⟩
      · exact ⟨i, (i : IntervalLift s).ordConnected.out hi (h hj) hz⟩)
    (by
      intro i j
      rcases hdir i j with ⟨h, e⟩ | ⟨h, e⟩
      · exact (congrArg _ e.symm).trans (map_map S.X₂ _ _ _ _)
      · exact ((congrArg _ e.symm).trans (map_map S.X₂ _ _ _ _)).symm)
  exact ⟨m, fun a ha => hm' ⟨a, ha⟩⟩

/-- The lift on the empty interval. -/
theorem nonempty_intervalLift : Nonempty (IntervalLift s) := by
  obtain ⟨m, -⟩ := exists_glue (s := s) (ι := Empty) Empty.elim (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim) (by simp [Opens.coe_iSup]; exact ordConnected_empty) (fun i => i.elim)
  exact ⟨m⟩

/-- Sections lift along a short exact sequence over an interval when the subsheaf has surjective
restrictions between intervals. -/
theorem surjective_app_of_shortExact (hS : S.ShortExact) (hF : IsIntervalFlasque S.X₁)
    (hU : (U : Set ℝ).OrdConnected) : Function.Surjective (S.g.hom.app (op U)) := by
  intro s
  obtain ⟨z⟩ := nonempty_intervalLift (s := s)
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ (univ : Set (IntervalLift s))
    (fun c _ hc y _ => by
      obtain ⟨b, hb⟩ := bddAbove_of_isChain c hc
      exact ⟨b, trivial, fun a ha => hb ha⟩) z trivial
  have hmU : U ≤ m.dom := by
    intro x hx
    by_contra hxm
    -- a point `y` of `U` outside `m.dom` and an interval `B ∋ y` joining it
    obtain ⟨y, hyU, hym, hadj⟩ : ∃ y ∈ U, y ∉ m.dom ∧ ∀ B : Set ℝ, IsOpen B → B.OrdConnected →
        y ∈ B → ((m.dom : Set ℝ) ∪ B).OrdConnected := by
      rcases (m.dom : Set ℝ).eq_empty_or_nonempty with he | ⟨a, ha⟩
      · exact ⟨x, hx, hxm, fun B _ hB _ => by rw [he, empty_union]; exact hB⟩
      · let A := (m.dom : Set ℝ)
        have hA : IsOpen A := m.dom.2
        have hside : (∀ b ∈ A, x < b) ∨ ∀ b ∈ A, b < x := by
          by_contra h
          push Not at h
          obtain ⟨⟨b, hb, hbx⟩, c, hc, hxc⟩ := h
          exact hxm (m.ordConnected.out hb hc ⟨not_lt.1 hbx, hxc⟩)
        rcases hside with hl | hr
        · have hbd : BddBelow A := ⟨x, fun b hb => (hl b hb).le⟩
          have hne : A.Nonempty := ⟨a, ha⟩
          have hnm : sInf A ∉ A := fun hy => by
            obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hA _ hy
            have hmem : sInf A - ε / 2 ∈ A := hball (by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
            linarith [csInf_le hbd hmem]
          refine ⟨sInf A, hU.out hx (m.le ha) ⟨le_csInf hne fun b hb => (hl b hb).le,
            csInf_le hbd ha⟩, hnm, fun B hB hBc hyB => ?_⟩
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hB _ hyB
          obtain ⟨b, hbA, hbε⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf A) hε)
          have hbB : b ∈ B := hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [csInf_le hbd hbA])
          exact (m.ordConnected.isPreconnected.union b hbA hbB hBc.isPreconnected).ordConnected
        · have hbd : BddAbove A := ⟨x, fun b hb => (hr b hb).le⟩
          have hne : A.Nonempty := ⟨a, ha⟩
          have hnm : sSup A ∉ A := fun hy => by
            obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hA _ hy
            have hmem : sSup A + ε / 2 ∈ A := hball (by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
            linarith [le_csSup hbd hmem]
          refine ⟨sSup A, hU.out (m.le ha) hx ⟨le_csSup hbd ha,
            csSup_le hne fun b hb => (hr b hb).le⟩, hnm, fun B hB hBc hyB => ?_⟩
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hB _ hyB
          obtain ⟨b, hbA, hbε⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup A) hε)
          have hbB : b ∈ B := hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [le_csSup hbd hbA])
          exact (m.ordConnected.isPreconnected.union b hbA hbB hBc.isPreconnected).ordConnected
    -- a lift near `y`
    have hls : TopCat.Presheaf.IsLocallySurjective S.g.hom :=
      (TopCat.Sheaf.isLocallySurjective_iff_epi S.g).2 hS.epi_g
    obtain ⟨W, hWU, ⟨t, ht⟩, hyW⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff S.g.hom).1 hls U s y hyU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 W.2 y hyW
    let B : Opens (TopCat.of ℝ) := ⟨Metric.ball y ε, Metric.isOpen_ball⟩
    have hBW : B ≤ W := hball
    have hBc : (B : Set ℝ).OrdConnected := (convex_ball y ε).ordConnected
    let tB := S.X₂.obj.map (homOfLE hBW).op t
    have htB : S.g.hom.app (op B) tB = S.X₃.obj.map (homOfLE (hBW.trans hWU)).op s := by
      have hn := ConcreteCategory.congr_hom (S.g.hom.naturality (homOfLE hBW).op) t
      simp only [ConcreteCategory.comp_apply] at hn
      rw [hn, ht]
      exact (ConcreteCategory.comp_apply _ _ _).symm.trans
        (ConcreteCategory.congr_hom (S.X₃.obj.map_comp _ _).symm s)
    -- correct it on the overlap
    have hdiff : S.g.hom.app (op (m.dom ⊓ B))
        (S.X₂.obj.map (homOfLE inf_le_left).op m.val -
          S.X₂.obj.map (homOfLE inf_le_right).op tB) = 0 := by
      have h₁ := ConcreteCategory.congr_hom
        (S.g.hom.naturality (homOfLE (inf_le_left : m.dom ⊓ B ≤ m.dom)).op) m.val
      have h₂ := ConcreteCategory.congr_hom
        (S.g.hom.naturality (homOfLE (inf_le_right : m.dom ⊓ B ≤ B)).op) tB
      simp only [ConcreteCategory.comp_apply] at h₁ h₂
      rw [map_sub, h₁, h₂, m.map_eq, htB, ← ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, sub_eq_zero]
      rfl
    obtain ⟨r, hr⟩ := exists_section_of_map_eq_zero hS _ hdiff
    obtain ⟨r', hr'⟩ := hF (m.dom ⊓ B) B (homOfLE inf_le_right)
      (by rw [Opens.coe_inf]; exact m.ordConnected.inter hBc) hBc r
    let t' := tB + S.f.hom.app (op B) r'
    have hagree : S.X₂.obj.map (homOfLE (inf_le_left : m.dom ⊓ B ≤ m.dom)).op m.val =
        S.X₂.obj.map (homOfLE (inf_le_right : m.dom ⊓ B ≤ B)).op t' := by
      have hn := ConcreteCategory.congr_hom
        (S.f.hom.naturality (homOfLE (inf_le_right : m.dom ⊓ B ≤ B)).op) r'
      simp only [ConcreteCategory.comp_apply] at hn
      rw [map_add, ← hn, hr', hr, add_sub_cancel]
    have hfg : ∀ z, S.g.hom.app (op B) (S.f.hom.app (op B) z) = 0 := fun z => by
      have := congrArg (fun φ : S.X₁ ⟶ S.X₃ => φ.hom.app (op B) z) S.zero
      exact this
    let V : Bool → Opens (TopCat.of ℝ) := fun b => cond b m.dom B
    let sf : ∀ b, S.X₂.obj.obj (op (V b))
      | true => m.val
      | false => t'
    obtain ⟨m', hm', hext⟩ := exists_glue (s := s) V sf
      (fun b => match b with | true => m.le | false => hBW.trans hWU)
      (fun b => match b with
        | true => m.map_eq
        | false => by
          show S.g.hom.app (op B) t' = _
          rw [map_add, hfg, add_zero]; exact htB)
      (by
        rw [iSup_bool_eq]
        exact hadj B B.2 hBc (Metric.mem_ball_self hε))
      (by
        intro i j
        match i, j with
        | true, true => rfl
        | false, false => rfl
        | true, false => exact hagree
        | false, true =>
          have := congrArg (S.X₂.obj.map (eqToHom (inf_comm B m.dom)).op) hagree.symm
          simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp] at this
          exact this)
    obtain ⟨htrue, etrue⟩ := hext true
    have hyB : y ∈ m'.dom := by
      obtain ⟨hfalse, -⟩ := hext false
      exact hfalse (Metric.mem_ball_self hε)
    exact hym ((hm.le_of_ge (mem_univ m') ⟨htrue, etrue⟩).1 hyB)
  have e : m.dom = U := le_antisymm m.le hmU
  refine ⟨S.X₂.obj.map (homOfLE hmU).op m.val, ?_⟩
  have hn := ConcreteCategory.congr_hom (S.g.hom.naturality (homOfLE hmU).op) m.val
  simp only [ConcreteCategory.comp_apply] at hn
  rw [hn, m.map_eq, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact ConcreteCategory.congr_hom (S.X₃.obj.map_id _) s

end Lifting

section Ext

variable [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) (TopCat.of ℝ))]

attribute [local instance] hasExt_of_hasDerivedCategory

/-- Sheaves with surjective restrictions between intervals have no higher cohomology on
intervals. -/
theorem ext_openSheaf_eq_zero (n : ℕ) :
    ∀ {F : TopCat.Sheaf (ModuleCat.{0} k) (TopCat.of ℝ)}, IsIntervalFlasque F →
      ∀ {V : Opens (TopCat.of ℝ)}, (V : Set ℝ).OrdConnected →
        ∀ x : Ext.{w} ((openSheafFunctor k).obj V) F (n + 1), x = 0 := by
  induction n with
  | zero =>
    intro F hF V hV x
    let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
    obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) (zero_add 1)
    obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective x₃
    obtain ⟨t, ht⟩ := surjective_app_of_shortExact hS hF hV (openSheafEquiv V S.X₃ g)
    have hg : (openSheafEquiv V S.X₂).symm t ≫ S.g = g := by
      apply (openSheafEquiv V S.X₃).injective
      rw [openSheafEquiv_comp, Equiv.apply_symm_apply]
      exact ht
    rw [Ext.addEquiv₀_symm_apply, ← hg, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]
    simp
  | succ n ih =>
    intro F hF V hV x
    let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
    obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) rfl
    have hQ : IsIntervalFlasque S.X₃ := by
      intro A B i hA hB z
      obtain ⟨a, ha⟩ := surjective_app_of_shortExact hS hF hA z
      obtain ⟨b, hb⟩ := surjective_map_of_injective S.X₂ i a
      refine ⟨S.g.hom.app (op B) b, ?_⟩
      have hn := ConcreteCategory.congr_hom (S.g.hom.naturality i.op) b
      simp only [ConcreteCategory.comp_apply] at hn
      rw [← ha, ← hb, hn]
    simp [ih hQ hV x₃]

/-- A morphism out of `k_{V ∖ Ω}` to a shift of a sheaf with surjective restrictions between
intervals is zero when `V` and `V ⊓ Ω` are intervals and restriction from the first to the second is
injective. -/
theorem relativeOpenSheaf_shiftedHom_eq_zero {F : TopCat.Sheaf (ModuleCat.{0} k) (TopCat.of ℝ)}
    (hF : IsIntervalFlasque F) {Ω V : Opens (TopCat.of ℝ)} (hV : (V : Set ℝ).OrdConnected)
    (hVΩ : ((V ⊓ Ω : Opens (TopCat.of ℝ)) : Set ℝ).OrdConnected)
    (hinj : Function.Injective (F.obj.map (homOfLE (inf_le_left : V ⊓ Ω ≤ V)).op)) (i : ℤ)
    (s : (DerivedCategory.singleFunctor _ 0).obj (relativeOpenSheaf k Ω V) ⟶
      ((DerivedCategory.singleFunctor _ 0).obj F)⟦i⟧) : s = 0 := by
  rcases lt_or_ge i 0 with hi | hi
  · exact shiftedHom_single_eq_zero_of_neg _ _ i hi s
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  obtain ⟨x, rfl⟩ := (Ext.homEquiv.{w, w} (C := TopCat.Sheaf (ModuleCat.{0} k) (TopCat.of ℝ))
    (X := relativeOpenSheaf k Ω V) (Y := F) (n := n)).surjective s
  suffices x = 0 by rw [this]; exact Ext.zero_hom _ _ _
  have hS := relativeOpenSheafSequence_shortExact (k := k) Ω V
  let S := relativeOpenSheafSequence (k := k) Ω V
  cases n with
  | zero =>
    obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective x
    suffices g = 0 by rw [this, map_zero]
    have h0 : cokernel.π _ ≫ g = 0 := by
      apply (openSheafEquiv V F).injective
      apply hinj
      refine (openSheafEquiv_map_comp _ _).symm.trans (Eq.trans ?_ (openSheafEquiv_map_comp _ _))
      exact congrArg _ ((cokernel.condition_assoc _ g).trans
        (Limits.zero_comp.trans Limits.comp_zero.symm))
    exact (cancel_epi (cokernel.π _)).1 (h0.trans Limits.comp_zero.symm)
  | succ n =>
    obtain ⟨x₁, rfl⟩ := Ext.contravariant_sequence_exact₃ hS F x
      (ext_openSheaf_eq_zero n hF hV _) (add_comm 1 n)
    cases n with
    | zero =>
      obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective x₁
      obtain ⟨t, ht⟩ := hF _ _ (homOfLE (inf_le_left : V ⊓ Ω ≤ V)) hVΩ hV
        (openSheafEquiv (V ⊓ Ω) F g)
      have hg : S.f ≫ (openSheafEquiv V F).symm t = g := by
        apply (openSheafEquiv (V ⊓ Ω) F).injective
        exact (openSheafEquiv_map_comp _ _).trans (by rw [Equiv.apply_symm_apply]; exact ht)
      rw [Ext.addEquiv₀_symm_apply, ← hg]
      exact (congrArg (fun z => hS.extClass.comp z _) (Ext.mk₀_comp_mk₀ S.f _).symm).trans
        (hS.extClass_comp_assoc _)
    | succ m =>
      have h0 : x₁ = 0 := ext_openSheaf_eq_zero m hF hVΩ x₁
      subst h0
      exact Ext.comp_zero _ _ _ _ _

/-- Supported stalks of a sheaf with surjective restrictions between intervals vanish at `x` when
small intervals around `x` meet `Ω` in intervals with injective restriction. -/
theorem supportStalkVanishes_of_intervals {F : TopCat.Sheaf (ModuleCat.{0} k) (TopCat.of ℝ)}
    (hF : IsIntervalFlasque F) {Ω : Opens (TopCat.of ℝ)} {x : ℝ}
    (h : ∀ V : Opens (TopCat.of ℝ), x ∈ V → ∃ W ≤ V, x ∈ W ∧ (W : Set ℝ).OrdConnected ∧
      ((W ⊓ Ω : Opens (TopCat.of ℝ)) : Set ℝ).OrdConnected ∧
        Function.Injective (F.obj.map (homOfLE (inf_le_left : W ⊓ Ω ≤ W)).op)) :
    SupportStalkVanishes Ω x ((DerivedCategory.singleFunctor _ 0).obj F) := fun i V hV _ => by
  obtain ⟨W, hWV, hxW, hW, hWΩ, hinj⟩ := h V hV
  exact ⟨W, hWV, hxW, relativeOpenSheaf_shiftedHom_eq_zero hF hW hWΩ hinj i _⟩

end Ext

end MicrolocalSheaf
