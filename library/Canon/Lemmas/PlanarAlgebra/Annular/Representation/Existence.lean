import Canon.PlanarAlgebra.AnnularTL.LowestWeight
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.Closure
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.Finite
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Corners
import Canon.Lemmas.PlanarAlgebra.Annular.StarRep.Gns

/-!
# Representations from positive invariant forms

An invariant whose lowest weight module carries a positive semidefinite invariant form is the
invariant of an irreducible Hilbert representation: the quotient of the free modules on diagrams
from the lowest weight by the null vectors of the form.  The quotient is finite-dimensional at
each boundary, as only finitely many diagrams span each lowest weight module.

## Main results

* `AnnularTL.Invariant.exists_finite_spanning`: the lowest weight modules are finitely spanned.
* `AnnularTL.Invariant.exists_irreducible_of_carriesPositiveForm`.
-/

namespace AnnularTL

open Finsupp

namespace Diagram

variable {n p : ℕ}

/-- At most as many curves cross as there are outer points. -/
theorem throughCount_le (D : Diagram n p) : D.throughCount ≤ p := by
  classical
  choose b hb using fun i : {i : Fin n // (D.arc (Sum.inl (0, i))).isRight} =>
    Sum.isRight_iff.1 i.2
  have hinj : Function.Injective fun i => (b i).2 := by
    intro i j he
    have e : b i = (b j).translate ((b i).1 - (b j).1) :=
      Prod.ext (by simp [Point.translate]) he
    have h1 := congrArg D.arc (hb i)
    rw [D.arc_arc, e, show (Sum.inr ((b j).translate _) : Boundary n p) =
      Boundary.translate _ (Sum.inr (b j)) from rfl, D.arc_translate, ← hb j, D.arc_arc] at h1
    exact Subtype.ext (congrArg Prod.snd (Sum.inl_injective h1))
  have := Fintype.card_le_of_injective _ hinj
  rwa [Fintype.card_fin, Fintype.card_subtype] at this

end Diagram

namespace Invariant

variable {inv : Invariant} {δ : ℝ}

/-- Loosely equivalent diagrams have the same class. -/
theorem classOf_eq_of_looselyEquivalent {x : ShadedObj} {D D' : ShadedDiagram inv.base x}
    (h : D.1.LooselyEquivalent D'.1) : inv.classOf D = inv.classOf D' := by
  refine ((Submodule.Quotient.eq _).2 ?_).symm
  cases inv <;> exact Submodule.subset_span (Or.inl ⟨D, D', h, rfl⟩)

/-- Diagrams with too few crossing curves vanish in a module of positive lowest weight. -/
theorem classOf_eq_zero_of_throughCount {k : ℕ+} {ω : ℂ} {x : ShadedObj}
    (D : ShadedDiagram (ShadedObj.marked k) x) (h : D.1.throughCount < 2 * (k : ℕ)) :
    (rotation k ω).classOf D = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr (Or.inl ⟨D, h, rfl⟩)))

/-- Turning by the rotation on the inside multiplies a class by `ω`. -/
theorem classOf_comp_rho {k : ℕ+} {ω : ℂ} {x : ShadedObj}
    (D D' : ShadedDiagram (ShadedObj.marked k) x) (h : D'.1 = D.1.comp (ShadedDiagram.rho k).1) :
    (rotation k ω).classOf D' = ω • (rotation k ω).classOf D :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inr (Or.inr ⟨D, D', h, rfl⟩)))

/-- A double loop on the inside multiplies a class by `t`. -/
theorem classOf_comp_doubleLoop {t : ℝ} {x : ShadedObj}
    (D D' : ShadedDiagram (ShadedObj.empty false) x)
    (h : D'.1 = D.1.comp (ShadedDiagram.doubleLoop false).1) :
    (loop t).classOf D' = (t : ℂ) • (loop t).classOf D :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inr ⟨D, D', h, rfl⟩))

/-- A closed curve kills a class when the double loop is zero. -/
theorem classOf_eq_zero_of_loops {s : Bool} {x : ShadedObj}
    (D : ShadedDiagram (ShadedObj.empty s) x) (h : D.1.loops ≠ 0) : (shading s).classOf D = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr ⟨D, h, rfl⟩))

/-- Two closed curves fewer keep a diagram from an empty boundary shaded, and composing with the
double loop gives it back. -/
theorem exists_remove_doubleLoop {s : Bool} {x : ShadedObj}
    (D : ShadedDiagram (ShadedObj.empty s) x) {e : ℕ} (he : D.1.loops = e + 2) :
    ∃ D₀ : ShadedDiagram (ShadedObj.empty s) x, D₀.1.loops = e ∧
      D.1 = D₀.1.comp (ShadedDiagram.doubleLoop s).1 := by
  obtain ⟨D, hsh⟩ := D
  simp only at he
  let D₀ : Diagram (ShadedObj.empty s).size x.size :=
    { D with loops := e, loops_eq_zero := fun a => a.2.elim0 }
  have hD₀ : D₀.IsShaded (.empty s) x := by
    refine ⟨fun a => a.2.elim0, fun hall i j hi hj => ?_⟩
    have := hsh.2 hall i j hi hj
    rw [he, Nat.add_mod_right] at this
    exact this
  exact ⟨⟨D₀, hD₀⟩, rfl,
    (Diagram.comp_concentric_eq (D := D₀) (D' := D) (e := 2) rfl
    (show D.loops = 2 + e by omega)).symm⟩

/-- The classes of finitely many diagrams span the lowest weight module. -/
theorem exists_finite_spanning (inv : Invariant) (x : ShadedObj) :
    ∃ s : Set (ShadedDiagram inv.base x), s.Finite ∧
      Submodule.span ℂ (inv.classOf '' s) = ⊤ := by
  refine ⟨{D | (∀ i, (Winding.wind D.1 i).2.natAbs ≤ 2) ∧ D.1.loops ≤ 1},
    (Diagram.finite_bounded _ _ 1).preimage Subtype.val_injective.injOn, ?_⟩
  generalize hS : Submodule.span ℂ
    (inv.classOf '' {D | (∀ i, (Winding.wind D.1 i).2.natAbs ≤ 2) ∧ D.1.loops ≤ 1}) = S
  have hsmall : ∀ D : ShadedDiagram inv.base x, D.1.loops ≤ 1 → inv.classOf D ∈ S := by
    intro D hD
    obtain ⟨c, hc⟩ := D.1.exists_twist_bounded
    have hloose : D.1.LooselyEquivalent (D.1.twist c) := ⟨c, rfl⟩
    rw [classOf_eq_of_looselyEquivalent (D' := ⟨_, D.2.twist c⟩) hloose, ← hS]
    exact Submodule.subset_span ⟨⟨_, D.2.twist c⟩, ⟨hc, hD⟩, rfl⟩
  have hall : ∀ D : ShadedDiagram inv.base x, inv.classOf D ∈ S := by
    intro D
    cases inv with
    | rotation k ω =>
      by_cases h : D.1.throughCount < 2 * (k : ℕ)
      · rw [classOf_eq_zero_of_throughCount D h]; exact zero_mem _
      · refine hsmall D (Nat.le_of_lt_succ (Nat.lt_succ_of_le ?_))
        have hle : D.1.throughCount ≤ (ShadedObj.marked k).size :=
          (Finset.card_filter_le _ _).trans (le_of_eq (Finset.card_fin _))
        have hpos : 0 < D.1.throughCount := by
          have := k.pos
          omega
        obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
        rw [D.1.loops_eq_zero (0, i) (Finset.mem_filter.1 hi).2]
        omega
    | loop t =>
      suffices ∀ e, ∀ D : ShadedDiagram (ShadedObj.empty false) x, D.1.loops = e →
          (loop t).classOf D ∈ S from this _ D rfl
      intro e
      induction e using Nat.strong_induction_on with
      | _ e ih =>
        intro D he
        rcases e with _ | _ | e
        · exact hsmall D (by omega)
        · exact hsmall D (by omega)
        · obtain ⟨D₀, h0, hD₀⟩ := exists_remove_doubleLoop D he
          rw [classOf_comp_doubleLoop D₀ D hD₀]
          exact Submodule.smul_mem _ _ (ih e (by omega) D₀ h0)
    | shading s =>
      by_cases h : D.1.loops = 0
      · exact hsmall D (by omega)
      · rw [classOf_eq_zero_of_loops D h]; exact zero_mem _
  rw [eq_top_iff]
  rintro v -
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Submodule.Quotient.mk_add]; exact add_mem hf hg
  | single D a =>
    rw [← mul_one a, ← Finsupp.smul_single', Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ _ (hall D)

/-- The radial diagram at the lowest weight, which generates the module. -/
abbrev radial (inv : Invariant) : ShadedDiagram inv.base inv.base :=
  ⟨Diagram.id _, Diagram.isShaded_id _⟩

/-- The class of a rotation is a power of `ω` times that of the radial diagram. -/
theorem classOf_rotation (k : ℕ+) (ω : ℂ) (j : ℕ) :
    ∀ D : ShadedDiagram (rotation k ω).base (rotation k ω).base,
      D.1 = Diagram.rotation _ (2 * (j : ℤ)) →
        (rotation k ω).classOf D = ω ^ j • (rotation k ω).classOf (radial (rotation k ω)) := by
  induction j with
  | zero =>
    intro D hD
    rw [pow_zero, one_smul]
    congr 1
    exact Subtype.ext (hD.trans (by rw [Nat.cast_zero, mul_zero, Diagram.rotation_zero]))
  | succ j ih =>
    intro D hD
    have hD' : D.1 = (Diagram.rotation (ShadedObj.marked k).size (2 * (j : ℤ))).comp
        (ShadedDiagram.rho k).1 := by
      refine hD.trans ?_
      rw [show 2 * ((j + 1 : ℕ) : ℤ) = 2 * (j : ℤ) + 2 by push_cast; ring]
      exact (Diagram.rotation_comp_rotation 2 (2 * (j : ℤ))).1.symm
    have hsh : ∀ i : ℕ, Diagram.IsShaded (.marked k) (.marked k)
        (Diagram.rotation (ShadedObj.marked k).size (2 * (i : ℤ))) := by
      intro i
      induction i with
      | zero => rw [Nat.cast_zero, mul_zero, Diagram.rotation_zero]; exact Diagram.isShaded_id _
      | succ i ih' =>
        have := ih'.comp (ShadedDiagram.rho k).2
        rw [show 2 * ((i + 1 : ℕ) : ℤ) = 2 * (i : ℤ) + 2 by push_cast; ring]
        rwa [show (ShadedDiagram.rho k).1 = Diagram.rotation _ 2 from rfl,
          (Diagram.rotation_comp_rotation _ _).1] at this
    refine (classOf_comp_rho (ω := ω) ⟨_, hsh j⟩ D hD').trans ?_
    exact (congrArg (ω • ·) (ih ⟨_, hsh j⟩ rfl)).trans
      ((smul_smul _ _ _).trans (congrArg (· • _) (pow_succ' ω j).symm))

/-- At the lowest weight every class is a multiple of that of the radial diagram. -/
theorem classOf_base (inv : Invariant) (D : ShadedDiagram inv.base inv.base) :
    inv.classOf D ∈ ℂ ∙ inv.classOf (radial inv) := by
  cases inv with
  | rotation k ω =>
    by_cases h : D.1.throughCount < 2 * (k : ℕ)
    · rw [classOf_eq_zero_of_throughCount D h]; exact zero_mem _
    · have hfull : D.1.throughCount = 2 * (k : ℕ) :=
        le_antisymm D.1.throughCount_le (not_lt.1 h)
      obtain ⟨j, hj⟩ := ShadedDiagram.exists_looselyEquivalent_rotation (k := k) D hfull
      obtain ⟨c, hc⟩ := id hj
      rw [classOf_eq_of_looselyEquivalent (D' := ⟨_, D.2.twist c⟩) ⟨c, rfl⟩,
        classOf_rotation k ω j ⟨_, D.2.twist c⟩ hc]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  | loop t =>
    suffices ∀ e, ∀ D : ShadedDiagram (loop t).base (loop t).base,
        D.1.loops = e → (loop t).classOf D ∈ ℂ ∙ (loop t).classOf (radial (loop t)) from
      this _ D rfl
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ih =>
      intro D he
      obtain ⟨hD, hpar⟩ := ShadedDiagram.exists_eq_concentric (s := false) (s' := false) D
      rcases e with _ | _ | e
      · have hr : D = radial (loop t) := Subtype.ext (hD.trans
          ((congrArg Diagram.concentric he).trans
            (Diagram.eq_concentric (Diagram.id 0)).symm))
        rw [hr]
        exact Submodule.mem_span_singleton_self _
      · rw [he] at hpar
        simp at hpar
      · obtain ⟨D₀, h0, hD₀⟩ := exists_remove_doubleLoop (s := false) D he
        rw [classOf_comp_doubleLoop D₀ D hD₀]
        exact Submodule.smul_mem _ _ (ih e (by omega) D₀ h0)
  | shading s =>
    by_cases h : D.1.loops = 0
    · have hr : D = radial (shading s) := Subtype.ext
        ((ShadedDiagram.exists_eq_concentric (s := s) (s' := s) D).1.trans
          ((congrArg Diagram.concentric h).trans (Diagram.eq_concentric (Diagram.id 0)).symm))
      rw [hr]
      exact Submodule.mem_span_singleton_self _
    · rw [classOf_eq_zero_of_loops D h]; exact zero_mem _

/-- A sesquilinear form with real squares is Hermitian. -/
theorem conj_symm_of_im_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    (B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (h : ∀ v, (B v v).im = 0) (u v : M) :
    starRingEnd ℂ (B v u) = B u v := by
  have h1 := h (u + v)
  have h2 := h (u + Complex.I • v)
  simp [h u, h v] at h1 h2
  apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im] <;> linarith

/-- An invariant whose lowest weight module carries a positive semidefinite invariant form is
the invariant of an irreducible Hilbert representation. -/
theorem exists_irreducible_of_carriesPositiveForm (inv : Invariant) (hv : inv.IsValid)
    (h : inv.CarriesPositiveForm δ) :
    ∃ V : ShadedRep.{0} δ, V.IsIrreducible ∧ V.HasInvariant inv := by
  classical
  obtain ⟨B, hinv, hpos, hnorm⟩ := h
  let cls : ∀ x, (ShadedDiagram inv.base x →₀ ℂ) →ₗ[ℂ] inv.LowestWeightModule x :=
    fun x => (inv.relations x).mkQ
  let core : ∀ x, PreInnerProductSpace.Core ℂ (ShadedDiagram inv.base x →₀ ℂ) := fun x =>
    { inner := fun u v => B x (cls x u) (cls x v)
      conj_inner_symm := fun u v =>
        conj_symm_of_im_eq_zero (B x) (fun w => (hpos x w).2) (cls x u) (cls x v)
      re_inner_nonneg := fun u => (hpos x _).1
      add_left := fun u v w => by simp
      smul_left := fun u v a => by simp }
  let L : ∀ x y, ShadedDiagram x y →
      (ShadedDiagram inv.base x →₀ ℂ) →ₗ[ℂ] (ShadedDiagram inv.base y →₀ ℂ) :=
    fun x y T => Finsupp.lift _ ℂ _ fun D =>
      Finsupp.single ⟨T.1.comp D.1, T.2.comp D.2⟩ ((δ : ℂ) ^ T.1.circles D.1)
  have hLs : ∀ {x y} (T : ShadedDiagram x y) (D : ShadedDiagram inv.base x) (a : ℂ),
      L x y T (Finsupp.single D a) = Finsupp.single ⟨T.1.comp D.1, T.2.comp D.2⟩
        (a * (δ : ℂ) ^ T.1.circles D.1) := fun T D a => by
    simp [L]
  have hsingle : ∀ {x} (D : ShadedDiagram inv.base x) (a : ℂ),
      cls x (Finsupp.single D a) = a • inv.classOf D := fun {x} D a => by
    rw [← mul_one a, ← Finsupp.smul_single', map_smul, mul_one]
    rfl
  have hadj : ∀ {x y} (T : ShadedDiagram x y) m n, (core y).inner (L x y T m) n =
      (core x).inner m (L y x ⟨T.1.adjoint, T.2.adjoint⟩ n) := by
    intro x y T m n
    show B y (cls y (L x y T m)) (cls y n) = B x (cls x m) (cls x (L y x _ n))
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, LinearMap.add_apply, hf, hg]
    | single D a =>
      induction n using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp [map_add, hf, hg]
      | single D' a' =>
        rw [hLs, hLs, hsingle, hsingle, hsingle, hsingle]
        simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, map_mul,
          map_pow, Complex.conj_ofReal]
        have := hinv x y T D D' ⟨T.1.comp D.1, T.2.comp D.2⟩
          ⟨T.1.adjoint.comp D'.1, T.2.adjoint.comp D'.2⟩ rfl rfl
        linear_combination (starRingEnd ℂ a * a') * this
  obtain ⟨V, instN, instI, q, act, hq, hinner, hact⟩ :=
    StarFamily.exists_representation_of_form core L
      (fun T => ⟨T.1.adjoint, T.2.adjoint⟩) hadj
  -- what dies in the module dies in the quotient
  have hker : ∀ {x} (m n : ShadedDiagram inv.base x →₀ ℂ), cls x m = cls x n → q x m = q x n := by
    intro x m n he
    have : cls x (m - n) = 0 := by rw [map_sub, he, sub_self]
    rw [← sub_eq_zero, ← map_sub, ← inner_self_eq_zero (𝕜 := ℂ), hinner]
    show B x (cls x (m - n)) (cls x (m - n)) = 0
    simp [this]
  let e : ∀ {x}, ShadedDiagram inv.base x → V x := fun {x} D => q x (Finsupp.single D 1)
  have hspan : ∀ x (v : V x), v ∈ Submodule.span ℂ (Set.range (e (x := x))) := by
    intro x v
    obtain ⟨m, rfl⟩ := hq x v
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | single D a =>
      rw [← mul_one a, ← Finsupp.smul_single', map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, rfl⟩)
  have he : ∀ {x} (D : ShadedDiagram inv.base x) (m : ShadedDiagram inv.base x →₀ ℂ),
      inv.classOf D = cls x m → e D = q x m := fun D m hm => hker _ _ hm
  have hfin : ∀ x, FiniteDimensional ℂ (V x) := by
    intro x
    obtain ⟨s, hs, hspan'⟩ := exists_finite_spanning inv x
    refine ⟨Submodule.fg_def.2 ⟨e '' s, hs.image _, eq_top_iff.2 fun v _ => ?_⟩⟩
    obtain ⟨m, rfl⟩ := hq x v
    have hm : cls x m ∈ Submodule.span ℂ (inv.classOf '' s) := by
      rw [hspan']; exact Submodule.mem_top
    rw [show inv.classOf '' s = cls x '' ((fun D => Finsupp.single D 1) '' s) by
      rw [Set.image_image]; rfl, Submodule.span_image] at hm
    obtain ⟨m', hm', hmm'⟩ := hm
    rw [← hker m' m hmm', show e '' s = q x '' ((fun D => Finsupp.single D 1) '' s) by
      rw [Set.image_image], Submodule.span_image]
    exact ⟨m', hm', rfl⟩
  -- the operators of diagrams
  let op : ∀ {x y}, ShadedDiagram x y → (V x →L[ℂ] V y) := fun {x y} T =>
    haveI := hfin x
    LinearMap.toContinuousLinearMap (act x y T)
  have hop : ∀ {x y} (T : ShadedDiagram x y) (D : ShadedDiagram inv.base x),
      op T (e D) = (δ : ℂ) ^ T.1.circles D.1 • e ⟨T.1.comp D.1, T.2.comp D.2⟩ := fun T D => by
    show act _ _ T (q _ _) = _
    rw [hact, hLs, one_mul, ← mul_one ((δ : ℂ) ^ _), ← Finsupp.smul_single', map_smul, mul_one]
  have hext : ∀ {x y} (f g : V x →L[ℂ] V y), (∀ D, f (e D) = g (e D)) → f = g := fun f g hfg =>
    ContinuousLinearMap.ext fun v => by
      induction hspan _ v using Submodule.span_induction with
      | mem a ha => obtain ⟨D, rfl⟩ := ha; exact hfg D
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
      | smul c a _ ha => simp [ha]
  have hcls : ∀ {x} (D D' : ShadedDiagram inv.base x) (a : ℂ),
      inv.classOf D = a • inv.classOf D' → e D = a • e D' := fun D D' a h => by
    rw [he D (a • Finsupp.single D' 1) (by rw [h, map_smul]; rfl), map_smul]
  let R : ShadedRep.{0} δ :=
    { space := V
      normedAddCommGroup := instN
      innerProductSpace := instI
      completeSpace := fun x => haveI := hfin x; FiniteDimensional.complete ℂ (V x)
      map := fun T => op T
      map_eq_of_looselyEquivalent := fun T T' hT => hext _ _ fun D => by
        obtain ⟨h1, h2⟩ := Diagram.LooselyEquivalent.comp hT (.refl D.1)
        rw [hop, hop, h2, hcls ⟨T.1.comp D.1, T.2.comp D.2⟩ ⟨T'.1.comp D.1, T'.2.comp D.2⟩ 1
          (by rw [one_smul]; exact classOf_eq_of_looselyEquivalent h1), one_smul]
      map_id := fun x hx => hext _ _ fun D => by
        rw [hop, D.1.circles_id_left, pow_zero, one_smul, ContinuousLinearMap.id_apply]
        exact congrArg e (Subtype.ext D.1.id_comp)
      map_comp := fun E T hET => hext _ _ fun D => by
        rw [ContinuousLinearMap.comp_apply, _root_.smul_apply, hop, map_smul, hop,
          hop, smul_smul, smul_smul, ← pow_add, ← pow_add, Diagram.circles_assoc]
        congr 1
        exact congrArg e (Subtype.ext (Diagram.comp_assoc _ _ _).symm)
      inner_map := fun {x y} T hT v w => by
        obtain ⟨m, rfl⟩ := hq x v
        obtain ⟨n, rfl⟩ := hq y w
        show inner ℂ (act x y T (q x m)) (q y n) = inner ℂ (q x m) (act y x _ (q y n))
        rw [hact, hact, hinner, hinner]
        exact hadj T m n }
  let v₀ : V inv.base := e ⟨Diagram.id _, Diagram.isShaded_id _⟩
  have hv₀ : v₀ ≠ 0 := fun h0 => by
    have := hinner inv.base (Finsupp.single ⟨Diagram.id _, Diagram.isShaded_id _⟩ 1)
      (Finsupp.single ⟨Diagram.id _, Diagram.isShaded_id _⟩ 1)
    rw [show q inv.base (Finsupp.single _ 1) = v₀ from rfl, h0, inner_zero_left] at this
    exact one_ne_zero ((this.trans hnorm).symm)
  have hline : ℂ ∙ v₀ = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    refine Submodule.span_le.2 ?_ (hspan _ v)
    rintro _ ⟨D, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (classOf_base inv D)
    exact Submodule.mem_span_singleton.2 ⟨a, (hcls D _ a ha.symm).symm⟩
  have horbit : ∀ {y} (D : ShadedDiagram inv.base y), R.map D v₀ = e D := fun D => by
    show op D (e _) = _
    rw [hop, D.1.circles_id_right, pow_zero, one_smul]
    exact congrArg e (Subtype.ext D.1.comp_id)
  have hnt : Nontrivial (V inv.base) := ⟨⟨v₀, 0, hv₀⟩⟩
  refine ⟨R, ⟨⟨inv.base, hnt⟩, fun W hW => ?_⟩, ?_⟩
  · have := StarFamily.closedIrreducible_of_cyclic_line (H := ShadedDiagram)
      (V := R.space) (act := fun x y T => R.map T) (fun T => ⟨T.1.adjoint, T.2.adjoint⟩)
      (fun T v w => R.inner_map T _ v w) hline (fun y => by
        refine eq_top_iff.2 fun v _ => Submodule.le_topologicalClosure _ ?_
        refine Submodule.span_mono ?_ (hspan y v)
        rintro _ ⟨D, rfl⟩
        exact ⟨D, horbit D⟩) W hW.1 (fun {x y} T v hv => hW.2 x y T v hv)
    rcases this with h' | h'
    · exact Or.inl fun x => by rw [h']; rfl
    · exact Or.inr fun x => by rw [h']; rfl
  · have hzero : ∀ (k : ℕ+) (ω : ℂ), inv = rotation k ω → ∀ x : ShadedObj,
        x.size < 2 * (k : ℕ) → Subsingleton (V x) := by
      rintro k ω rfl x hx
      refine ⟨fun a b => ?_⟩
      suffices ∀ a : V x, a = 0 by rw [this a, this b]
      intro a
      induction hspan x a using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨D, rfl⟩ := hu
        rw [he D 0 (by
          rw [map_zero]
          exact classOf_eq_zero_of_throughCount D (lt_of_le_of_lt D.1.throughCount_le hx)),
          map_zero]
      | zero => rfl
      | add u v _ _ hu hv => rw [hu, hv, add_zero]
      | smul c u _ hu => rw [hu, smul_zero]
    -- both double loops multiply every class by the scalar
    have hdouble : ∀ (a : ℂ) (s : Bool),
        (∀ (D' : ShadedDiagram inv.base (.empty s)), 2 ≤ D'.1.loops →
          ∀ D : ShadedDiagram inv.base (.empty s),
            D'.1 = (ShadedDiagram.doubleLoop s).1.comp D.1 → inv.classOf D' = a • inv.classOf D) →
        R.map (ShadedDiagram.doubleLoop s) = a • ContinuousLinearMap.id ℂ _ := by
      intro a s ha
      refine hext _ _ fun D => ?_
      show op _ (e D) = _
      rw [hop]
      rw [hcls ⟨_, (ShadedDiagram.doubleLoop s).2.comp D.2⟩ D a (ha _ (by
        show 2 ≤ D.1.loops + 2 + _
        omega) D rfl)]
      rw [show (ShadedDiagram.doubleLoop s).1.circles D.1 = 0 from rfl, pow_zero, one_smul]
      rfl
    cases inv with
    | rotation k ω =>
      refine ⟨⟨⟨.marked k, rfl, hnt⟩, hzero k ω rfl⟩, fun v _ => ?_⟩
      change V (rotation k ω).base at v
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hline.ge (Submodule.mem_top (x := v)))
      refine (map_smul (op (x := (rotation k ω).base) (y := (rotation k ω).base)
        (ShadedDiagram.rho k)) a v₀).trans ?_
      have h1 : op (x := (rotation k ω).base) (y := (rotation k ω).base)
          (ShadedDiagram.rho k) v₀ = ω • v₀ :=
        (horbit (ShadedDiagram.rho k)).trans (hcls _ ⟨Diagram.id _, Diagram.isShaded_id _⟩ ω
          (classOf_comp_rho _ _ (Diagram.id_comp _).symm))
      exact (congrArg (a • ·) h1).trans (smul_comm a ω v₀)
    | loop t =>
      refine ⟨⟨⟨.empty false, rfl, hnt⟩, fun x hx => absurd hx (Nat.not_lt_zero _)⟩, hv,
        fun s => hdouble _ s ?_⟩
      intro D' _ D hD'
      refine classOf_comp_doubleLoop D D' ?_
      refine hD'.trans ((Diagram.eq_concentric _).trans
        ((congrArg Diagram.concentric ?_).trans (Diagram.eq_concentric _).symm))
      show D.1.loops + 2 + 0 = 2 + D.1.loops + 0
      omega
    | shading s₀ =>
      refine ⟨⟨⟨.empty s₀, rfl, hnt⟩, fun x hx => absurd hx (Nat.not_lt_zero _)⟩, fun s => ?_,
        hnt, ?_⟩
      swap
      · refine ⟨fun v w => ?_⟩
        suffices ∀ v : V (.empty !s₀), v = 0 from (this v).trans (this w).symm
        intro v
        induction hspan _ v using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨D, rfl⟩ := hu
          have hl := (ShadedDiagram.exists_eq_concentric (s := s₀) (s' := !s₀) D).2
          refine (he D 0 ?_).trans (map_zero _)
          rw [map_zero]
          exact classOf_eq_zero_of_loops D fun h0 => by simp [h0] at hl
        | zero => rfl
        | add u v _ _ hu hv => rw [hu, hv, add_zero]
        | smul c u _ hu => rw [hu, smul_zero]
      rw [hdouble 0 s fun D' hl D _ => by
        rw [zero_smul]; exact classOf_eq_zero_of_loops D' (by omega)]
      exact zero_smul ℂ _

end Invariant

end AnnularTL
