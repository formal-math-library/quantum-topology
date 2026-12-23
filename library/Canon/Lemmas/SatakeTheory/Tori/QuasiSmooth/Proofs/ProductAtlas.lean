import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.SatakeTheory.Tori.QuasiSmooth.Proofs.Coproducts

/-!
# Products of prestacks with quasi-smooth atlases

The product of two smooth atlases by affines is one of the product of the prestacks, and its
algebras are the coproducts of the algebras of the two atlases.  So products keep smooth atlases
whose algebras stay quasi-smooth in coproducts with quasi-smooth ones.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 8.1.

## Main definitions

* `SatakeTheory.Tori.HasQuasiSmoothAtlas X`: such an atlas of `X` exists.

## Main results

* `SatakeTheory.Tori.exists_isSmoothPoint_prod`: the affine of a pair.
* `SatakeTheory.Tori.HasQuasiSmoothAtlas.prod`: products.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- **The affine of a pair of smooth points of the factors** is a smooth point of the product that
maps to every point whose images lie in the two affines, and its algebra keeps quasi-smoothness
when theirs do. -/
theorem exists_isSmoothPoint_prod {x : X.points _⦋0⦌} {y : Y.points _⦋0⦌} (hx : IsSmoothPoint X x)
    (hy : IsSmoothPoint Y y) (hkx : KeepsQuasiSmooth (hoObj (X.proj.app _ x)))
    (hky : KeepsQuasiSmooth (hoObj (Y.proj.app _ y))) :
    ∃ w : (Prestack.prod X Y).points _⦋0⦌, IsSmoothPoint (Prestack.prod X Y) w ∧
      KeepsQuasiSmooth (hoObj ((Prestack.prod X Y).proj.app _ w)) ∧
      ∀ z, Nonempty (Edge x ((Hom.points (prod.fst X Y)).app _ z)) →
        Nonempty (Edge y ((Hom.points (prod.snd X Y)).app _ z)) → Nonempty (Edge w z) := by
  have := animatedAlgebras.quasicategory k
  have hX : leftFibrations X.proj := X.property
  have hY : leftFibrations Y.proj := Y.property
  have hW : leftFibrations (Prestack.prod X Y).proj := (Prestack.prod X Y).property
  have := quasicategory_of_leftFibrations hX
  have := quasicategory_of_leftFibrations hY
  have : Quasicategory (Prestack.prod X Y).points := quasicategory_of_leftFibrations hW
  have : Quasicategory (pullback X.proj Y.proj) := quasicategory_of_leftFibrations hW
  let τ := altSlice.forget (SSet.const x : Δ[0] ⟶ X.points)
  let ρ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hρ : leftFibrations ρ := altSlice.leftFibrations_forget _
  have := quasicategory_of_leftFibrations hτ
  have := quasicategory_of_leftFibrations hρ
  let p := pullback.fst X.proj Y.proj
  let q := pullback.snd X.proj Y.proj
  have hp : leftFibrations p :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) _ _ hY
  have hq : leftFibrations q :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _ hX
  -- the affine over the product
  let a₁ := pullback.snd τ p
  have ha₁ : leftFibrations a₁ :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _ hτ
  have hl : leftFibrations (a₁ ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ ha₁ hq
  let a₂ := pullback.snd ρ (a₁ ≫ q)
  have ha₂ : leftFibrations a₂ :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _ hρ
  have ha : leftFibrations (a₂ ≫ a₁) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ ha₂ ha₁
  have := quasicategory_of_leftFibrations ha₁
  have := quasicategory_of_leftFibrations ha₂
  have hA : IsAffineMorphismWith (Prestack.prod X Y).proj {e | animatedAlgebras.IsSmooth e}
      (a₂ ≫ a₁) :=
    IsAffineMorphismWith.comp isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge hW
      (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ ha₁ hW) rfl
      (IsAffineMorphismWith.of_isPullback isSmooth_δ_one
        animatedAlgebras.isSmooth_of_isInvertibleEdge hY (l := a₁ ≫ q)
        (Category.assoc _ _ _) hy (IsPullback.of_hasPullback ρ (a₁ ≫ q)) hl)
      (IsAffineMorphismWith.of_isPullback isSmooth_δ_one
        animatedAlgebras.isSmooth_of_isInvertibleEdge hX pullback.condition hx
        (IsPullback.of_hasPullback τ p) hp)
  -- it is corepresented over the coproduct of the two algebras
  let r₁ := ρ ≫ Y.proj
  let r₂ := τ ≫ X.proj
  have hr₁ : leftFibrations r₁ := MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hρ hY
  have hr₂ : leftFibrations r₂ := MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hτ hX
  have hix := HomInitial.isStronglyInitial_identity x
  have hiy := HomInitial.isStronglyInitial_identity y
  obtain ⟨w₀, hw₀⟩ := (isAffineMorphism_of_isStronglyInitial (animatedAlgebras.hasPushouts k) r₂
    (q := 𝟙 _) (MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _)
    (by rwa [Category.comp_id]) ⟨_, hix⟩
    (animatedAlgebras.exists_isStronglyInitial k)).exists_isStronglyInitial_pullback hr₁ hiy
  let i := ((IsPullback.of_hasPullback ρ (a₁ ≫ q)).paste_vert ((IsPullback.of_hasPullback τ
    p).paste_vert (IsPullback.of_hasPullback X.proj Y.proj)).flip).isoPullback
  have ht := (isStronglyInitial_app_iff_of_isIso i.inv w₀).2 hw₀
  refine ⟨(a₂ ≫ a₁).app _ (i.inv.app _ w₀), IsAffineMorphismWith.of_isStronglyInitial isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge hW hA ha (altSlice.leftFibrations_forget _) ht
    (HomInitial.isStronglyInitial_identity _) (SSet.yonedaEquiv_const _), ?_, fun z hzx hzy => ?_⟩
  · have h : i.inv ≫ (a₂ ≫ a₁) ≫ (Prestack.prod X Y).proj = pullback.fst r₁ r₂ ≫ r₁ :=
      (congrArg (i.inv ≫ · ≫ Y.proj) (pullback.condition (f := ρ) (g := a₁ ≫ q)).symm).trans
        (congrArg (· ≫ r₁) (IsPullback.isoPullback_inv_fst _))
    refine (keepsQuasiSmooth_of_isStronglyInitial hr₁ hr₂ hiy hix hw₀ ?_ ?_).of_iso
      (eqToIso (congrArg hoObj (congrArg (fun φ => φ.app _ w₀) h)))
    · exact hky.of_iso (eqToIso (congrArg (fun v => hoObj (Y.proj.app _ v))
        (SSet.yonedaEquiv_const y)))
    · exact hkx.of_iso (eqToIso (congrArg (fun v => hoObj (X.proj.app _ v))
        (SSet.yonedaEquiv_const x)))
  -- lifts of the two edges give a point of the affine over `z`
  · have hlift : ∀ {Z : SSet.{u + 1}} [Quasicategory Z] {v v' : Z _⦋0⦌}, Nonempty (Edge v v') →
        ∃ r, (altSlice.forget (SSet.const v : Δ[0] ⟶ Z)).app _ r = v' := fun {Z _ v v'} ⟨e⟩ => by
      obtain ⟨l, -, hl⟩ := (altSlice.leftFibrations_forget
        (SSet.const v : Δ[0] ⟶ Z)).exists_lift_edge (sliceIdentity v) e.edge
          (e.src_eq.trans (SSet.yonedaEquiv_const v).symm)
      exact ⟨(altSlice (SSet.const v : Δ[0] ⟶ Z)).δ 0 l, by
        rw [SSet.δ_naturality_apply, hl, e.tgt_eq]⟩
    obtain ⟨r, hr⟩ := hlift hzx
    obtain ⟨r', hr'⟩ := hlift hzy
    obtain ⟨t₁, -, ht₁⟩ := LeftClass.exists_pullback_vertex (f := τ) (g := p) r z hr
    obtain ⟨t₂, -, ht₂⟩ := LeftClass.exists_pullback_vertex (f := ρ) (g := a₁ ≫ q) r' t₁ (by
      rw [hr', NatTrans.comp_app_apply, ht₁]
      rfl)
    obtain ⟨e⟩ := ht.nonempty_edge t₂
    exact ⟨(e.map (a₂ ≫ a₁)).ofEq rfl (by rw [NatTrans.comp_app_apply, ht₂, ht₁])⟩

/-- A prestack with a smooth atlas by affines whose algebras keep quasi-smoothness. -/
def HasQuasiSmoothAtlas (X : Prestack k) : Prop :=
  ∃ (ι : Type (u + 1)) (v : ι → X.points _⦋0⦌), IsSmoothAtlas X v ∧
    ∀ i, KeepsQuasiSmooth (hoObj (X.proj.app _ (v i)))

/-- **Products of such prestacks** have such atlases. -/
theorem HasQuasiSmoothAtlas.prod (hX : HasQuasiSmoothAtlas X) (hY : HasQuasiSmoothAtlas Y) :
    HasQuasiSmoothAtlas (Prestack.prod X Y) := by
  obtain ⟨ι, v, hv, hkv⟩ := hX
  obtain ⟨κ, v', hv', hkv'⟩ := hY
  choose w hw hkw hwz using fun ij : ι × κ =>
    exists_isSmoothPoint_prod (hv.1 ij.1) (hv'.1 ij.2) (hkv ij.1) (hkv' ij.2)
  refine ⟨ι × κ, w, ⟨hw, fun y P => ?_⟩, hkw⟩
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  have := quasicategory_of_leftFibrations (Prestack.prod X Y).property
  -- reach the prime from an affine of the first factor, then from one of the second
  obtain ⟨i, y', e₁, ⟨d₁⟩, P', hP'⟩ := exists_lift_of_isJointlySurjective _
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) X.proj Y.proj Y.property)
    pullback.condition hv.2 y P
  obtain ⟨j, z, e₂, ⟨d₂⟩, h₂⟩ := exists_lift_of_isJointlySurjective _
    (MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) X.proj Y.proj X.property)
    rfl hv'.2 y' P'
  have := quasicategory₂_truncation (E := (Prestack.prod X Y).points)
  have := quasicategory₂_truncation (E := X.points)
  let t : Edge.CompStruct e₁ e₂ _ := Edge.CompStruct.ofTruncated
    (Truncated.Edge.compStruct (A := (truncation 2).obj (Prestack.prod X Y).points)
      e₁.toTruncated e₂.toTruncated)
  obtain ⟨d⟩ := hwz (i, j) z ⟨Edge.ofTruncated (Truncated.Edge.comp
    (A := (truncation 2).obj X.points) d₁.toTruncated
      (e₂.map (Hom.points (prod.fst X Y))).toTruncated)⟩ ⟨d₂⟩
  exact ⟨(i, j), z, _, d, mem_range_pointMap_comp _ _ t hP' h₂⟩

end SatakeTheory.Tori

end
