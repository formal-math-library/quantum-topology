import Canon.Lemmas.MainEquivalence.Torsors.DiscPlaces
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.OffPoints

/-!
# Points of a torsor before and after a modification

Off the graphs of the points of a modification, a point of the modified torsor over a point of the
torsor is its image, moved by a point of the group. We study this point of the group for sections on
the charts of a curve: it is regular off the points, and near these it is a loop times arcs.

## Main definitions

* `LanglandsStatement.Modification.IsMovedBy`: points that differ by a point of the group.

## Main results

* `LanglandsStatement.Modification.IsMovedBy.apply_mem_ring`: regularity.
* `LanglandsStatement.Modification.IsMovedBy.exists_eq_mul`: loops times arcs.
* `LanglandsStatement.Modification.exists_isMovedBy_generic`: sections on two charts.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands
open ClassicalLanglands.FunctionField (fromOverlap)
open ClassicalLanglands.Picard (TwoChartCover)
open scoped MonObj

namespace AlgebraicGeometry

/-- Maps to a separated scheme agree on the spectrum of a reduced algebra if they do so on that of a
larger algebra. -/
theorem eq_of_algHomEquivSpec_comp_eq {k A B : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [_root_.IsReduced A] {f : A →ₐ[k] B} (hf : Function.Injective f)
    {Y : Over (Spec (CommRingCat.of k))} [IsSeparated Y.hom]
    {u v : (Spec (.of A)).asOver (Spec (.of k)) ⟶ Y}
    (h : algHomEquivSpec f ≫ u = algHomEquivSpec f ≫ v) : u = v := by
  have : IsDominant (algHomEquivSpec f).left :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 <| by
      change RingHom.ker f.toRingHom ≤ nilradical A
      rw [(RingHom.injective_iff_ker_eq_bot f.toRingHom).1 hf]
      exact bot_le⟩
  have : IsReduced ((Spec (.of A)).asOver (Spec (.of k))).left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of A)))
  exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated Y.hom
    ((Over.w _).trans (Over.w _).symm) (algHomEquivSpec f).left (congrArg Over.Hom.left h))

/-- There is one map to the spectrum of an algebra that is the base ring. -/
theorem eq_of_bijective_algebraMap {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (hA : Function.Bijective (algebraMap k A)) {T : Over (Spec (CommRingCat.of k))}
    (u v : T ⟶ (Spec (.of A)).asOver (Spec (.of k))) : u = v := by
  have : IsIso ((Spec (.of A)).asOver (Spec (.of k))).hom := by
    have : IsIso (CommRingCat.ofHom (algebraMap k A)) :=
      (ConcreteCategory.isIso_iff_bijective _).2 hA
    exact inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (algebraMap k A))))
  exact Over.OverMorphism.ext ((cancel_mono ((Spec (.of A)).asOver (Spec (.of k))).hom).1
    ((Over.w u).trans (Over.w v).symm))

end AlgebraicGeometry

namespace LanglandsStatement.Modification

section Basic

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {I : Type u} [Fintype I]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {R : Type u} [CommRing R] [Algebra k R]
  {A : Type u} [CommRing A] [Algebra k A] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} (M : Modification A x P)
  {S T : Over (Spec (CommRingCat.of k))}

/-- A point of the modified torsor *comes* from one of the torsor by a point of the group: off the
graphs it is the image of the latter, moved by the point of the group. -/
def IsMovedBy (t : T ⟶ P.tot) (t' : T ⟶ M.source.tot) (m : T ⟶ G) : Prop :=
  ∃ s : T ⟶ (P.pullback (offToBase x M.map)).tot, s ≫ P.pullbackFst _ = t ∧
    t' = lift (s ≫ M.off.hom) m ≫ M.source.act

variable {M} {t : T ⟶ P.tot} {t' : T ⟶ M.source.tot} {m : T ⟶ G}

theorem IsMovedBy.comp (h : M.IsMovedBy t t' m) (f : S ⟶ T) :
    M.IsMovedBy (f ≫ t) (f ≫ t') (f ≫ m) := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨f ≫ s, Category.assoc _ _ _, by rw [comp_lift_assoc, Category.assoc]⟩

/-- Moving both points. -/
theorem IsMovedBy.act (h : M.IsMovedBy t t' m) (b b' : T ⟶ G) :
    M.IsMovedBy (lift t b ≫ P.act) (lift t' b' ≫ M.source.act) (b⁻¹ * m * b') := by
  obtain ⟨s, rfl, rfl⟩ := h
  refine ⟨lift s b ≫ (P.pullback (offToBase x M.map)).act, ?_, ?_⟩
  · rw [Category.assoc, P.act_pullbackFst, comp_lift_assoc, lift_fst_assoc, lift_snd]
  · rw [← SatakeTheory.Tori.lift_act_mapOver, ← M.source.action.act_mul, ← M.source.action.act_mul,
      mul_assoc, mul_inv_cancel_left]

/-- The two points lie over the same point. -/
theorem IsMovedBy.proj_eq (h : M.IsMovedBy t t' m) :
    t ≫ P.proj = t' ≫ M.source.proj ≫ X ◁ algHomEquivSpec M.map := by
  obtain ⟨s, rfl, rfl⟩ := h
  have h : (s ≫ M.off.hom) ≫ M.source.proj =
      s ≫ (P.pullback (offToBase x M.map)).proj ≫ graphsComplementι _ := by
    rw [Category.assoc, M.off.isPullback.w]
  have h' := M.source.lift_act_proj (s ≫ M.off.hom) m
  simp only [Category.assoc] at h h' ⊢
  rw [reassoc_of% h', reassoc_of% h, SchemeTorsor.pullbackFst_proj]
  rfl

/-- Equivariant maps to a torsor that agree off the graphs. -/
theorem IsMovedBy.map_eq (hm : M.IsMovedBy t t' m) {H Y : Over (Spec (CommRingCat.of k))} [GrpObj H]
    {F : SchemeTorsor H Y} {π : G ⟶ H} {h : P.tot ⟶ F.tot} {h' : M.source.tot ⟶ F.tot}
    (hh : M.off.hom ≫ h' = P.pullbackFst _ ≫ h)
    (hh' : M.source.act ≫ h' = lift (fst _ _ ≫ h') (snd _ _ ≫ π) ≫ F.act) :
    t' ≫ h' = lift (t ≫ h) (m ≫ π) ≫ F.act := by
  obtain ⟨s, rfl, rfl⟩ := hm
  rw [Category.assoc, hh', comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc, hh,
    Category.assoc]

/-- The point of the group is unique. -/
theorem IsMovedBy.unique {m' : T ⟶ G} (h : M.IsMovedBy t t' m) (h' : M.IsMovedBy t t' m') :
    m = m' := by
  obtain ⟨s, hs, ht⟩ := h
  obtain ⟨s', hs', ht'⟩ := h'
  have hp {s : T ⟶ (P.pullback (offToBase x M.map)).tot} {m : T ⟶ G}
      (h : t' = lift (s ≫ M.off.hom) m ≫ M.source.act) :
      (s ≫ (P.pullback (offToBase x M.map)).proj) ≫ graphsComplementι _ = t' ≫ M.source.proj := by
    rw [h, Category.assoc, Category.assoc, SchemeTorsor.lift_act_proj, Category.assoc,
      M.off.isPullback.w]
  obtain rfl : s = s' := (P.isPullback_pullbackFst _).hom_ext (hs.trans hs'.symm)
    (graphsComplement.hom_ext ((hp ht).trans (hp ht').symm))
  exact (M.source.existsUnique_translation (s ≫ M.off.hom) t' (by
    simp only [ht, Category.assoc, SchemeTorsor.lift_act_proj])).unique ht.symm ht'.symm

variable [IsSeparated X.hom]

/-- Points over the same point off the graphs differ by a point of the group. -/
theorem exists_isMovedBy {V : X.left.Opens} (hV : ∀ i s, (paramTuple x M.map i).left s ∉ V)
    (h : t ≫ P.proj = t' ≫ M.source.proj ≫ X ◁ algHomEquivSpec M.map)
    (hT : ⊤ ≤ (t' ≫ M.source.proj ≫ fst _ _).left ⁻¹ᵁ V) : ∃ m, M.IsMovedBy t t' m := by
  obtain ⟨c, hc⟩ := SatakeTheory.CoarseFunctor.exists_lift_graphsComplement
    (x := paramTuple x M.map) (t' ≫ M.source.proj) fun p =>
      (mem_graphsComplementOpens _ _).2 fun i ⟨s, hs⟩ => hV i s (by
        have e := congrArg (fst X ((Spec (.of A)).asOver (Spec (.of k)))).left hs
        have h : (fst X _).left ((t' ≫ M.source.proj).left p) ∈ V := hT (x := p) trivial
        rw [← e] at h
        exact (congrArg (fun g : _ ⟶ X.left => g s ∈ V)
          (Limits.pullback.lift_fst (paramTuple x M.map i).left (𝟙 _) _)).mp h)
  have h₁ : t ≫ P.proj = c ≫ offToBase x M.map := by
    rw [h, offToBase, reassoc_of% hc]
  let s := (P.isPullback_pullbackFst (offToBase x M.map)).lift t c h₁
  have hs : s ≫ (P.pullback (offToBase x M.map)).proj = c := IsPullback.lift_snd _ _ _ _
  obtain ⟨m, hm, -⟩ := M.source.existsUnique_translation (s ≫ M.off.hom) t' (by
    rw [← hc, Category.assoc, M.off.isPullback.w, reassoc_of% hs])
  exact ⟨m, s, IsPullback.lift_fst _ _ _ _, hm.symm⟩

/-- **Sections on a disc differ by a loop times arcs** from others, if these differ by the loop. -/
theorem IsMovedBy.exists_eq_mul (hA : Function.Bijective (algebraMap k A)) {B C : Type u}
    [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] [_root_.IsReduced B] {i : B →ₐ[k] C}
    (hi : Function.Injective i) {σ : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot}
    {τ : (Spec (.of B)).asOver (Spec (.of k)) ⟶ M.source.tot}
    {g : (Spec (.of C)).asOver (Spec (.of k)) ⟶ G}
    (hg : M.IsMovedBy (algHomEquivSpec i ≫ σ) (algHomEquivSpec i ≫ τ) g) {s : S ⟶ P.tot}
    {s' : S ⟶ M.source.tot} (hs : s ≫ P.proj = s' ≫ M.source.proj ≫ X ◁ algHomEquivSpec M.map)
    {φ : (Spec (.of B)).asOver (Spec (.of k)) ⟶ S}
    (hφ : φ ≫ s' ≫ M.source.proj ≫ fst _ _ = σ ≫ P.proj ≫ fst _ _) :
    ∃ b b' : (Spec (.of B)).asOver (Spec (.of k)) ⟶ G, σ = lift (φ ≫ s) b ≫ P.act ∧
      ∀ m, M.IsMovedBy (algHomEquivSpec i ≫ φ ≫ s) (algHomEquivSpec i ≫ φ ≫ s') m →
        m = (algHomEquivSpec i ≫ b) * g * (algHomEquivSpec i ≫ b') := by
  have : IsSeparated ((Spec (.of R)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsSeparated (Spec.map _))
  have : IsSeparated (X ⊗ (Spec (.of R)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsSeparated (Limits.pullback.fst _ _ ≫ X.hom))
  have h₁ : σ ≫ P.proj = τ ≫ M.source.proj ≫ X ◁ algHomEquivSpec M.map :=
    eq_of_algHomEquivSpec_comp_eq hi (by simpa using hg.proj_eq)
  have h₂ : (φ ≫ s') ≫ M.source.proj = τ ≫ M.source.proj := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (eq_of_bijective_algebraMap hA _ _)
    rw [Category.assoc, Category.assoc, hφ, reassoc_of% h₁, whiskerLeft_fst, Category.assoc]
  have h₃ : (φ ≫ s) ≫ P.proj = σ ≫ P.proj := by
    rw [h₁, Category.assoc, hs, ← Category.assoc τ, ← h₂]
    simp only [Category.assoc]
  obtain ⟨b, hb, -⟩ := P.existsUnique_translation (φ ≫ s) σ h₃
  obtain ⟨b', hb', -⟩ := M.source.existsUnique_translation (φ ≫ s') τ h₂
  refine ⟨b, b'⁻¹, hb.symm, fun m hm => ?_⟩
  have h := hm.act (algHomEquivSpec i ≫ b) (algHomEquivSpec i ≫ b')
  rw [← comp_lift_assoc, ← comp_lift_assoc, hb, hb'] at h
  rw [← h.unique hg, GrpObj.comp_inv, ← mul_assoc, mul_inv_cancel_right, mul_inv_cancel_left]

end Basic

section Generic

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left] {I : Type u} [Fintype I]
  {R : Type u} [CommRing R] [Algebra k R] {A : Type u} [CommRing A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}

/-- The generic point maps to the spectrum of the stalk at a rational point, and functions that come
from the latter are regular there. -/
theorem exists_stalkPoint (H : Type u) [CommRing H] [HopfAlgebra k H]
    {g : (Spec (.of (FunctionField X))).asOver (Spec (.of k)) ⟶ X}
    (hg : g.left = X.left.fromSpecStalk (genericPoint X.left))
    (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ σ : (Spec (.of (FunctionField X))).asOver (Spec (.of k)) ⟶
        Over.mk (X.left.fromSpecStalk (ratPointImage z) ≫ X.hom),
      σ.left ≫ X.left.fromSpecStalk (ratPointImage z) = g.left ∧
      ∀ (n : Over.mk (X.left.fromSpecStalk (ratPointImage z) ≫ X.hom) ⟶ hopfGroup k H) (a : H),
        algHomEquivSpec.symm (σ ≫ n) a ∈ (FunctionField.place z).ring := by
  let e := X.left.presheaf.stalkSpecializes (genericPoint_specializes (ratPointImage z))
  have he : Spec.map e ≫ X.left.fromSpecStalk (ratPointImage z) = g.left :=
    (Scheme.SpecMap_stalkSpecializes_fromSpecStalk _).trans hg.symm
  have hw : Spec.map e ≫ X.left.fromSpecStalk (ratPointImage z) ≫ X.hom =
      ((Spec (.of (FunctionField X))).asOver (Spec (.of k))).hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.hom) he).trans (Over.w g))
  refine ⟨Over.homMk (Spec.map e) hw, he, fun n a => ⟨Spec.preimage n.left a, ?_⟩⟩
  have hs : Spec.preimage (Spec.map e ≫ n.left) = Spec.preimage n.left ≫ e :=
    Spec.map_injective (by rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage])
  exact (ConcreteCategory.congr_hom hs a).symm

/-- **The point of the group between sections on an open set** is regular off the points of the
modification. -/
theorem IsMovedBy.apply_mem_ring {H : Type u} [CommRing H] [HopfAlgebra k H]
    {P : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {M : Modification A x P} {S : Over (Spec (CommRingCat.of k))} {j : S ⟶ X}
    [IsOpenImmersion j.left] {V : X.left.Opens} (hV : ∀ i s, (paramTuple x M.map i).left s ∉ V)
    {t : S ⟶ P.tot} {t' : S ⟶ M.source.tot}
    (h : t ≫ P.proj = t' ≫ M.source.proj ≫ X ◁ algHomEquivSpec M.map)
    (hj : t' ≫ M.source.proj ≫ fst _ _ = j)
    {g : (Spec (.of (FunctionField X))).asOver (Spec (.of k)) ⟶ S}
    (hg : (g ≫ j).left = X.left.fromSpecStalk (genericPoint X.left))
    {m : (Spec (.of (FunctionField X))).asOver (Spec (.of k)) ⟶ hopfGroup k H}
    (hm : M.IsMovedBy (g ≫ t) (g ≫ t') m) {z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    (hz : ratPointImage z ∈ V) (hz' : ratPointImage z ∈ Set.range j.left) (a : H) :
    algHomEquivSpec.symm m a ∈ (FunctionField.place z).ring := by
  let q := X.left.fromSpecStalk (ratPointImage z)
  have hr : Set.range q ⊆ Set.range j.left := by
    rw [Scheme.range_fromSpecStalk]
    exact fun y hy => hy.mem_open j.left.isOpenEmbedding.isOpen_range hz'
  let r : Over.mk (q ≫ X.hom) ⟶ S := Over.homMk (IsOpenImmersion.lift j.left q hr) (by
    have := IsOpenImmersion.lift_fac j.left q hr
    rw [← Over.w j, reassoc_of% this]
    rfl)
  have hrj : (r ≫ j).left = q := IsOpenImmersion.lift_fac j.left q hr
  have hT : ⊤ ≤ ((r ≫ t') ≫ M.source.proj ≫ fst _ _).left ⁻¹ᵁ V := fun y _ => by
    have hy : q y ⤳ ratPointImage z :=
      (Scheme.range_fromSpecStalk (x := ratPointImage z)).le ⟨y, rfl⟩
    rw [Category.assoc, hj]
    exact congrArg (fun f : _ ⟶ X.left => f y ∈ V) hrj ▸ hy.mem_open V.2 hz
  obtain ⟨n, hn⟩ := exists_isMovedBy (t := r ≫ t) (t' := r ≫ t') hV (by
    rw [Category.assoc, h, Category.assoc]) hT
  obtain ⟨σ, hσ, h'⟩ := exists_stalkPoint H hg z
  have hσr : σ ≫ r = g := Over.OverMorphism.ext ((cancel_mono j.left).1
    ((Category.assoc _ _ _).trans ((congrArg (σ.left ≫ ·) hrj).trans hσ)))
  obtain rfl : m = σ ≫ n := hm.unique (by
    rw [← hσr, Category.assoc, Category.assoc]
    exact hn.comp σ)
  exact h' n a

variable (C : TwoChartCover X.hom)

omit [AlgebraicGeometry.IsIntegral X.left] in
theorem genericValue_eq : algHomEquivSpec (fromOverlap C) ≫ algHomEquivSpec C.toTwoChartCurve.i₁ ≫
    C.ι₁ = genericValue C := by
  rw [genericValue, ← Category.assoc, ← algHomEquivSpec_comp]
  rfl

/-- **The transitions of sections on two charts** before and after a modification. -/
theorem exists_isMovedBy_generic {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {M : Modification A x P}
    {V : X.left.Opens} (hV : ∀ i s, (paramTuple x M.map i).left s ∉ V)
    (hη : genericPoint X.left ∈ V)
    {s₀ : (Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k)) ⟶ P.tot}
    {s₁ : (Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k)) ⟶ P.tot}
    {s₀' : (Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k)) ⟶ M.source.tot}
    {s₁' : (Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k)) ⟶ M.source.tot}
    (h₀ : s₀ ≫ P.proj = s₀' ≫ M.source.proj ≫ X ◁ algHomEquivSpec M.map)
    (hι : s₀' ≫ M.source.proj ≫ fst _ _ = C.ι₀)
    {b b' : (Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k)) ⟶ G}
    (hb : algHomEquivSpec C.toTwoChartCurve.i₁ ≫ s₁ =
      lift (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ s₀) b ≫ P.act)
    (hb' : algHomEquivSpec C.toTwoChartCurve.i₁ ≫ s₁' =
      lift (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ s₀') b' ≫ M.source.act) :
    ∃ m₀ m₁, M.IsMovedBy (algHomEquivSpec (fromOverlap C) ≫
        algHomEquivSpec C.toTwoChartCurve.i₀ ≫ s₀) (algHomEquivSpec (fromOverlap C) ≫
          algHomEquivSpec C.toTwoChartCurve.i₀ ≫ s₀') m₀ ∧
      M.IsMovedBy (algHomEquivSpec (fromOverlap C) ≫
        algHomEquivSpec C.toTwoChartCurve.i₁ ≫ s₁) (algHomEquivSpec (fromOverlap C) ≫
          algHomEquivSpec C.toTwoChartCurve.i₁ ≫ s₁') m₁ ∧
      (algHomEquivSpec (fromOverlap C) ≫ b) * m₁ =
        m₀ * (algHomEquivSpec (fromOverlap C) ≫ b') := by
  have he : (algHomEquivSpec (fromOverlap C) ≫ algHomEquivSpec C.toTwoChartCurve.i₀ ≫ s₀') ≫
      M.source.proj ≫ fst _ _ = genericValue C := by
    rw [← genericValue_eq, ← C.isPullback_ι.w, ← hι]
    simp only [Category.assoc]
  obtain ⟨m, hm⟩ := exists_isMovedBy (M := M) (t := algHomEquivSpec (fromOverlap C) ≫
      algHomEquivSpec C.toTwoChartCurve.i₀ ≫ s₀) (t' := algHomEquivSpec (fromOverlap C) ≫
        algHomEquivSpec C.toTwoChartCurve.i₀ ≫ s₀') hV (by simp only [Category.assoc, h₀])
    fun y _ => by
      have hy : X.left.fromSpecStalk (genericPoint X.left) y ⤳ genericPoint X.left :=
        (Scheme.range_fromSpecStalk (x := genericPoint X.left)).le ⟨y, rfl⟩
      rw [he]
      exact congrArg (fun f : _ ⟶ X.left => f y ∈ V) (genericValue_left C) ▸ hy.mem_open V.2 hη
  refine ⟨m, _, hm, ?_, mul_inv_cancel_left _ _⟩
  have h := hm.act (algHomEquivSpec (fromOverlap C) ≫ b) (algHomEquivSpec (fromOverlap C) ≫ b')
  rw [← comp_lift_assoc, ← comp_lift_assoc, ← hb, ← hb', mul_assoc] at h
  exact h

end Generic

end LanglandsStatement.Modification

end
