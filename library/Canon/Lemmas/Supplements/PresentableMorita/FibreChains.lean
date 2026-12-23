/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CobordismGeneral.Localisation.Components
import Canon.Lemmas.FurtherTheory.InfinityCat.KanValues
import Canon.Lemmas.InfinityCat.Operators.PointwiseFibre
import Canon.Lemmas.Supplements.PresentableMorita.Chains
import Canon.Lemmas.Quasicategory.NerveCube

/-!
# The left fibration of chains in the fibres of a coCartesian fibration

The chains of a given length in the fibres of a coCartesian fibration form a left fibration over
its base.  Its fibre over a vertex is the core of the category of chains in the fibre there.

## Main definitions and results

* `Supplements.leftFibrations_fibreChains`
* `Supplements.isPullback_coreToChains`: the fibres.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
  InfinityCat InfinityCat.Straightening

noncomputable section

namespace Supplements

variable {V W : SSet.{u}} (w : W ⟶ V) (K : SSet.{u})

/-- The diagrams in `W` whose transformations have coCartesian members. -/
def leftDiagrams : ((ihom K).obj W).Subcomplex :=
  ⨅ k : K _⦋0⦌, (leftPart w).preimage (SSet.evalAt W k)

variable {w K}

/-- A simplex of diagrams lies among them if its values do. -/
theorem mem_leftDiagrams {n : SimplexCategoryᵒᵖ} {x : ((ihom K).obj W).obj n} :
    x ∈ (leftDiagrams w K).obj n ↔ ∀ k, (SSet.evalAt W k).app n x ∈ (leftPart w).obj n := by
  rw [leftDiagrams, Subfunctor.iInf_obj, Set.mem_iInter]
  rfl

/-- The members of an edge of diagrams. -/
theorem evalAt_app_edge (k : K _⦋0⦌) (e : ((ihom K).obj W) _⦋1⦌) :
    (SSet.evalAt W k).app _ e = ((ihom.ev K).app W).app _ (K.σ 0 k, e) :=
  congrArg (fun y => ((ihom.ev K).app W).app _ (y, e))
    (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => K.map r.op k) (Subsingleton.elim _ _))

/-- **The diagrams in a coCartesian fibration form a left fibration** over the diagrams in its base
when their transformations have coCartesian members. -/
theorem leftFibrations_leftDiagrams [SSet.Quasicategory V] (hw : IsCoCartesianFibration w) :
    SSet.leftFibrations ((leftDiagrams w K).ι ≫ (ihom K).map w) := by
  have := hw.1
  rintro _ _ _ ⟨i, hi⟩
  rename_i n
  refine ⟨fun {a b} sq => ?_⟩
  cases n with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
    obtain ⟨e, he, hf, hc⟩ := hw.exists_ihom_lift K
      ((leftDiagrams w K).ι.app _ (a.app _ (SSet.horn.face 0 1 (by decide)))) (SSet.yonedaEquiv b)
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.horn.ι_ι (0 : Fin 2) 1 (by decide),
          Category.assoc, ← sq.w, SSet.yonedaEquiv_comp, SSet.horn.yonedaEquiv_ι]
        rfl)
    have he' : e ∈ (leftDiagrams w K).obj _ := mem_leftDiagrams.2 fun k =>
      mem_leftPart_edge hw ((congrArg (IsCoCartesianEdge w) (evalAt_app_edge k e)).mpr (hc k))
    let e' : (leftDiagrams w K : SSet.{u}) _⦋1⦌ := ⟨e, he'⟩
    refine ⟨⟨⟨SSet.yonedaEquiv.symm e', SSet.horn.hom_ext _ _ fun j hj => ?_, ?_⟩⟩⟩
    · obtain rfl : j = 1 := by fin_cases j <;> simp_all
      rw [← SSet.horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← Category.assoc, SSet.horn.ι_ι,
        SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.horn.yonedaEquiv_ι]
      exact Subtype.ext he
    · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
      exact (congrArg (((leftDiagrams w K).ι ≫ (ihom K).map w).app _)
        (SSet.yonedaEquiv.apply_symm_apply e')).trans hf
  | succ n =>
    have h : ∃ σ : Δ[n + 2] ⟶ (ihom K).obj W, Λ[n + 2, i].ι ≫ σ = a ≫ (leftDiagrams w K).ι ∧
        σ ≫ (ihom K).map w = b := by
      rcases eq_or_ne i 0 with rfl | h0
      · refine isCoCartesianEdge_ihom_map hw.1 _ (fun k => ?_) n (a ≫ (leftDiagrams w K).ι) b
          ((Category.assoc _ _ _).trans sq.w) rfl
        rw [← evalAt_app_edge]
        exact isCoCartesianEdge_of_mem (mem_leftDiagrams.1 (a.app _ _).2 k)
      · have sq' : CommSq (a ≫ (leftDiagrams w K).ι) Λ[n + 2, i].ι ((ihom K).map w) b :=
          ⟨(Category.assoc _ _ _).trans sq.w⟩
        have : HasLiftingProperty Λ[n + 2, i].ι ((ihom K).map w) :=
          (SSet.mem_innerFibrations _) _
            (SSet.innerHornInclusions.intro i (Fin.pos_of_ne_zero h0) hi)
        exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
    obtain ⟨σ, hσ, hσb⟩ := h
    have hm : SSet.yonedaEquiv σ ∈ (leftDiagrams w K).obj _ := mem_leftDiagrams.2 fun k => by
      rw [← SSet.yonedaEquiv_comp]
      have h : SSet.Subcomplex.range (a ≫ (leftDiagrams w K).ι ≫ SSet.evalAt W k) ≤ leftPart w := by
        rintro m _ ⟨y, rfl⟩
        exact mem_leftDiagrams.1 (a.app _ y).2 k
      refine mem_leftPart_of_horn hw hi.ne (SSet.Subcomplex.lift _ h) _ ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hσ).trans
        ((Category.assoc _ _ _).trans (SSet.Subcomplex.lift_ι _ h).symm))
    let s : (leftDiagrams w K : SSet.{u}) _⦋n + 2⦌ := ⟨_, hm⟩
    have hσ' : SSet.yonedaEquiv.symm s ≫ (leftDiagrams w K).ι = σ :=
      SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
        (congrArg ((leftDiagrams w K).ι.app _) (SSet.yonedaEquiv.apply_symm_apply s)))
    refine ⟨⟨⟨SSet.yonedaEquiv.symm s, (cancel_mono (leftDiagrams w K).ι).1 ?_, ?_⟩⟩⟩
    · rw [Category.assoc, hσ', hσ]
    · rw [← Category.assoc, hσ', hσb]

variable (w) (l : SimplexCategory)

/-- A chain in a fibre, as a diagram. -/
def fibreChains.toDiagrams :
    (fibreChains w l : SSet.{u}) ⟶ leftDiagrams w (SSet.stdSimplex.obj l) :=
  SSet.Subcomplex.lift ((fibreChains w l).ι ≫ fst _ _) <| by
    rintro n _ ⟨x, rfl⟩
    refine mem_leftDiagrams.2 fun i => ?_
    have h := x.2.2
    rw [Subfunctor.iInf_obj] at h
    exact Set.mem_iInter.1 h i

/-- The chains in the fibres are the diagrams over constant ones. -/
theorem isPullback_fibreChains : IsPullback (fibreChains.toDiagrams w l)
    ((fibreChains w l).ι ≫ snd _ _) ((leftDiagrams w _).ι ≫ (ihom _).map w)
    (MonoidalClosed.curry (snd _ V)) := by
  have h₀ : fibreChains.toDiagrams w l ≫ (leftDiagrams w _).ι ≫ (ihom _).map w =
      ((fibreChains w l).ι ≫ snd _ _) ≫ MonoidalClosed.curry (snd _ V) := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact x.2.1
  have hl (s : PullbackCone ((leftDiagrams w _).ι ≫ (ihom (SSet.stdSimplex.{u}.obj l)).map w)
      (MonoidalClosed.curry (snd _ V))) :
      SSet.Subcomplex.range (lift (s.fst ≫ (leftDiagrams w _).ι) s.snd) ≤ fibreChains w l := by
    rintro n _ ⟨y, rfl⟩
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) y
    refine ⟨h, ?_⟩
    rw [Subfunctor.iInf_obj]
    exact Set.mem_iInter.2 (mem_leftDiagrams.1 (s.fst.app n y).2)
  refine ⟨⟨h₀⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => SSet.Subcomplex.lift _ (hl s)) (fun s => rfl)
    (fun s => rfl) fun s m h h' => (cancel_mono (fibreChains w l).ι).1 ?_⟩⟩
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact (Category.assoc _ _ _).trans (congrArg (· ≫ (leftDiagrams w _).ι) h)
  · exact (Category.assoc _ _ _).trans h'

/-- **The chains in the fibres of a coCartesian fibration form a left fibration.** -/
theorem leftFibrations_fibreChains [SSet.Quasicategory V] {w : W ⟶ V}
    (hw : IsCoCartesianFibration w) (l : SimplexCategory) :
    SSet.leftFibrations ((fibreChains w l).ι ≫ snd _ _) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_fibreChains w l)
    (leftFibrations_leftDiagrams hw)

/-! ### The fibres -/

variable {w} (hw : IsCoCartesianFibration w) (v : V _⦋0⦌)

include hw in
/-- Invertible transformations of diagrams in a fibre have coCartesian members. -/
theorem evalAt_mem_leftPart {n : SimplexCategoryᵒᵖ}
    {x : ((ihom K).obj (fibre w v : SSet.{u})).obj n}
    (hx : x ∈ (core ((ihom K).obj (fibre w v : SSet.{u}))).obj n) (k : K _⦋0⦌) :
    (SSet.evalAt W k).app n (((ihom K).map (fibre w v).ι).app n x) ∈ (leftPart w).obj n := by
  intro e
  let φ := SSet.evalAt (fibre w v : SSet.{u}) k ≫ (fibre w v).ι
  have hφ : (ihom K).map (fibre w v).ι ≫ SSet.evalAt W k = φ :=
    SSet.NerveCube.ihom_map_evalAt _ k
  have hφw : φ ≫ w = SSet.const v := by
    rw [Category.assoc, fibre_ι_comp, SSet.comp_const]
  have h := isCoCartesianEdge_of_vertical_invertible hw _ ((hx e).map φ) (s := v)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hφw (op ⦋1⦌)) _).trans
      (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => V.map r.op v) (Subsingleton.elim _ _)))
  refine (congrArg (IsCoCartesianEdge w) ?_).mp h
  refine (NatTrans.naturality_apply φ e.op x).trans (congrArg (W.map e.op) ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hφ.symm n) x

include hw in
/-- A diagram in a fibre whose transformation has coCartesian members is in the core. -/
theorem mem_core_of_evalAt_mem [SSet.Quasicategory V] {n : SimplexCategoryᵒᵖ}
    {x : ((ihom K).obj (fibre w v : SSet.{u})).obj n}
    (hx : ∀ k, (SSet.evalAt W k).app n (((ihom K).map (fibre w v).ι).app n x) ∈
      (leftPart w).obj n) :
    x ∈ (core ((ihom K).obj (fibre w v : SSet.{u}))).obj n := by
  intro e
  have := hw.1
  have : SSet.Quasicategory (fibre w v : SSet.{u}) := inferInstance
  refine CobordismGeneral.Localisation.isInvertibleEdge_mk'
    (isInvertibleEdge_of_components (SSet.Edge.mk' _) fun k => ?_)
  let φ := SSet.evalAt (fibre w v : SSet.{u}) k
  have hφ : (ihom K).map (fibre w v).ι ≫ SSet.evalAt W k = φ ≫ (fibre w v).ι :=
    SSet.NerveCube.ihom_map_evalAt _ k
  refine IsCoCartesianEdge.invStruct_fibre
    (SSet.Edge.mk' (φ.app _ (((ihom K).obj (fibre w v : SSet.{u})).map e.op x))) ?_
  refine (congrArg (IsCoCartesianEdge w) ?_).mp (hx k e)
  refine Eq.trans ?_ (NatTrans.naturality_apply (φ ≫ (fibre w v).ι) e.op x).symm
  exact congrArg (W.map e.op) (ConcreteCategory.congr_hom (NatTrans.congr_app hφ n) x)

include hw in
/-- A family of diagrams in a fibre whose transformations have coCartesian members is a family in
the core. -/
theorem range_le_core [SSet.Quasicategory V] {T : SSet.{u}}
    (h : T ⟶ (ihom K).obj (fibre w v : SSet.{u})) (g : T ⟶ (leftDiagrams w K : SSet.{u}))
    (e : h ≫ (ihom K).map (fibre w v).ι = g ≫ (leftDiagrams w K).ι) :
    SSet.Subcomplex.range h ≤ core _ := by
  rintro n _ ⟨y, rfl⟩
  have hm := mem_leftDiagrams.1 (g.app n y).2
  have e' := ConcreteCategory.congr_hom (NatTrans.congr_app e n) y
  exact mem_core_of_evalAt_mem hw v fun k =>
    (congrArg (fun z => (SSet.evalAt W k).app n z ∈ (leftPart w).obj n) e').mpr (hm k)

/-- The core of the chains in a fibre, among the chains in the fibres. -/
def coreToChains :
    (core ((ihom (SSet.stdSimplex.{u}.obj l)).obj (fibre w v : SSet.{u})) : SSet.{u}) ⟶
      fibreChains w l :=
  SSet.Subcomplex.lift (lift ((core _).ι ≫ (ihom _).map (fibre w v).ι) (SSet.const v)) (by
    rintro n _ ⟨x, rfl⟩
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      ((ihom_map_fibre_ι_comp (SSet.stdSimplex.{u}.obj l) w v).trans
        (SSet.const_comp v _).symm) n) x.1
    refine ⟨h, ?_⟩
    rw [Subfunctor.iInf_obj]
    exact Set.mem_iInter.2 (evalAt_mem_leftPart hw v x.2))

/-- The chains in a fibre lie over its vertex. -/
theorem coreToChains_proj :
    coreToChains l hw v ≫ (fibreChains w l).ι ≫ snd _ _ = SSet.const v :=
  rfl

/-- The core of the chains in a fibre embeds. -/
instance : Mono (coreToChains l hw v) := by
  have h : Mono ((ihom (SSet.stdSimplex.{u}.obj l)).map (fibre w v).ι) := inferInstance
  refine ⟨fun a b hab => (cancel_mono (core _).ι).1
    ((cancel_mono ((ihom _).map (fibre w v).ι)).1 ?_)⟩
  exact congrArg (· ≫ (fibreChains w l).ι ≫ fst _ _) hab

/-- A chain in the fibres that lies over one vertex comes from the fibre there. -/
theorem exists_lift_coreToChains [SSet.Quasicategory V] {T : SSet.{u}}
    (g : T ⟶ (fibreChains w l : SSet.{u}))
    (hg : g ≫ (fibreChains w l).ι ≫ snd _ _ = SSet.const v) : ∃ h, h ≫ coreToChains l hw v = g := by
  let K := SSet.stdSimplex.{u}.obj l
  let g₁ := g ≫ (fibreChains w l).ι ≫ fst _ _
  have h₁ : g₁ ≫ (ihom K).map w = SSet.const (constVertex K v) :=
    (congrArg (g ≫ ·) (isPullback_fibreChains w l).w).trans
      ((congrArg (· ≫ MonoidalClosed.curry (snd K V)) hg).trans (SSet.const_comp _ _))
  let h := SSet.Subcomplex.lift g₁ (range_le_fibre _ _ _ h₁) ≫ (fibreIhomIso K w v).hom
  have hh : h ≫ (ihom K).map (fibre w v).ι = g₁ := by
    rw [← fibreIhomIso_inv_ι, Category.assoc, Iso.hom_inv_id_assoc, SSet.Subcomplex.lift_ι]
  have hc : SSet.Subcomplex.range h ≤ core _ :=
    range_le_core hw v h (g ≫ fibreChains.toDiagrams w l) hh
  refine ⟨SSet.Subcomplex.lift h hc, (cancel_mono (fibreChains w l).ι).1 ?_⟩
  exact CartesianMonoidalCategory.hom_ext _ _ hh
    ((congrArg (SSet.Subcomplex.lift h hc ≫ ·) (coreToChains_proj l hw v)).trans
      ((SSet.comp_const _ _).trans hg.symm))

/-- **The chains in one fibre** are the core of the functors from a simplex. -/
theorem isPullback_coreToChains [SSet.Quasicategory V] :
    IsPullback (coreToChains l hw v) (SSet.stdSimplex.isTerminalObj₀.from _)
      ((fibreChains w l).ι ≫ snd _ _) (SSet.const v : Δ[0] ⟶ V) := by
  have h₀ : coreToChains l hw v ≫ (fibreChains w l).ι ≫ snd _ _ =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ (SSet.const v : Δ[0] ⟶ V) :=
    (coreToChains_proj l hw v).trans (SSet.comp_const _ _).symm
  have h (s : PullbackCone ((fibreChains w l).ι ≫ snd _ _) (SSet.const v : Δ[0] ⟶ V)) :
      ∃ h, h ≫ coreToChains l hw v = s.fst :=
    exists_lift_coreToChains l hw v _ (s.condition.trans (SSet.comp_const _ _))
  exact ⟨⟨h₀⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => (h s).choose) (fun s => (h s).choose_spec)
    (fun s => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) fun s m hm _ =>
      (cancel_mono (coreToChains l hw v)).1 (hm.trans (h s).choose_spec.symm)⟩⟩

end Supplements

end
