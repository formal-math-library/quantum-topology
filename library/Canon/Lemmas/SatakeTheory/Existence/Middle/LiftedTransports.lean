import Canon.Lemmas.LanglandsTheory.Hecke.ValueSquare
import Canon.Lemmas.SatakeTheory.Existence.Middle.Transport

/-!
# Lifts of transports along left fibrations

Let `M` be a left fibration over a space `W` of points over operations.  Transports of parts on `W`,
their composites and the cylinders between them lift to `M`, and where `M` is constant along the
paths of a transport the map of spaces of the lift is a strict base change.

## Main definitions and results

* `SatakeTheory.IsTransportOver`: transports over transports.
* `SatakeTheory.exists_transportOver_of_isConstantAlong`: strict base change.
* `SatakeTheory.IsTransportOver.exists_isComposite`, `SatakeTheory.IsTransportOver.exists_isCylinder`:
  lifts of composites and cylinders.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral

noncomputable section

namespace SatakeTheory

/-- A homotopy of paths lifts along a left fibration from lifts of its start and of the two paths
between which it is. -/
theorem exists_lift_between {X T K : SSet.{u}} {q : X ⟶ T} (hq : leftFibrations q)
    (G : (K ⊗ Δ[1]) ⊗ (Δ[1] : SSet.{u}) ⟶ T) (v P₀ P₁ : K ⊗ Δ[1] ⟶ X) (hv : v ≫ q = ι₀ ≫ G)
    (h₀ : P₀ ≫ q = ι₀ ▷ Δ[1] ≫ G) (h₁ : P₁ ≫ q = ι₁ ▷ Δ[1] ≫ G) (e₀ : ι₀ ≫ P₀ = ι₀ ≫ v)
    (e₁ : ι₀ ≫ P₁ = ι₁ ≫ v) :
    ∃ L : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ X, L ≫ q = G ∧ ι₀ ≫ L = v ∧ ι₀ ▷ Δ[1] ≫ L = P₀ ∧
      ι₁ ▷ Δ[1] ≫ L = P₁ := by
  let i := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  let β : Δ[1] ⊗ K ⟶ K ⊗ Δ[1] := (β_ _ _).hom
  have : Mono (i ▷ K) := ⟨fun a b h => CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono i).1 (by simpa using h =≫ fst _ _)) (by simpa using h =≫ snd _ _)⟩
  have key : ∀ {Z : SSet.{u}} (R : (K ⊗ Δ[1]) ⊗ (Δ[1] : SSet.{u}) ⟶ Z),
      i ▷ K ▷ Δ[1] ≫ β ▷ Δ[1] ≫ R = (α_ _ _ _).hom ≫
        HigherCat.boundaryOneTensorDesc (ι₀ ▷ Δ[1] ≫ R) (ι₁ ▷ Δ[1] ≫ R) := by
    intro Z R
    have h := HigherCat.boundary_ι_whiskerRight_comp ((α_ _ _ _).inv ≫ β ▷ Δ[1] ≫ R)
    refine Eq.trans ?_ (congrArg ((α_ _ _ _).hom ≫ ·) h)
    rfl
  have comp : ∀ {Z Z' S : SSet.{u}} (b b' : S ⟶ Z) (γ : Z ⟶ Z'),
      HigherCat.boundaryOneTensorDesc b b' ≫ γ =
        HigherCat.boundaryOneTensorDesc (b ≫ γ) (b' ≫ γ) := by
    intro Z Z' S b b' γ
    ext n ⟨s, x⟩
    exact apply_ite (γ.app n) _ _ _
  obtain ⟨L, hL, hLu, hLv⟩ := hq.exists_homotopy_lift (i ▷ K) (β ▷ Δ[1] ≫ G)
    ((α_ _ _ _).hom ≫ HigherCat.boundaryOneTensorDesc P₀ P₁) (β ≫ v)
    (by rw [Category.assoc, comp, h₀, h₁, key]) (by rw [Category.assoc, hv]; rfl)
    (by
      refine (HigherCat.boundary_ι_whiskerRight_comp (β ≫ v)).trans ?_
      rw [show HigherCat.pathSpace.incl K 0 ≫ β ≫ v = ι₀ ≫ v from rfl,
        show HigherCat.pathSpace.incl K 1 ≫ β ≫ v = ι₁ ≫ v from rfl, ← e₀, ← e₁]
      rfl)
  let β' : K ⊗ Δ[1] ⟶ Δ[1] ⊗ K := (β_ _ _).hom
  have h := HigherCat.incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq (L := (α_ _ _ _).inv ≫ L)
    (b₀ := P₀) (b₁ := P₁) (by
      have := congrArg ((α_ _ _ _).inv ≫ ·) hLu
      simpa using this)
  refine ⟨β' ▷ Δ[1] ≫ L, ?_, ?_, h.1, h.2⟩
  · rw [Category.assoc, hL]
    rfl
  · exact congrArg (β' ≫ ·) hLv

variable {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}} {n : ℕ} {σ : ComposableArrows O n}
  {B W M : SSet.{u}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : M ⟶ nerve (Operation π)}
  {β' : M ⟶ B} {g : M ⟶ W} (hω : g ≫ ω = ω') (hβ : g ≫ β = β') {x y z : SubOperation π σ}
  {f : x ⟶ y} {h : y ⟶ z}

/-- A transport on a space over another lies *over* one there when its paths do. -/
def IsTransportOver (T' : PartTransport ω' β' f) (T : PartTransport ω β f) : Prop :=
  T'.path ≫ g = operationPointsMap hω _ ▷ Δ[1] ≫ T.path

variable {hω}

/-- Its map of spaces lies over the one below. -/
@[reassoc]
theorem IsTransportOver.target {T' : PartTransport ω' β' f} {T : PartTransport ω β f}
    (hT : IsTransportOver hω T' T) :
    T'.target ≫ operationPointsMap hω _ = operationPointsMap hω _ ≫ T.target := by
  refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rw [Category.assoc, operationPointsMap_snd, Category.assoc, ← T.ι₁_path,
    ← reassoc_of% T'.ι₁_path, hT, ι₁_comp_assoc]

/-- Transports over transports, along an equal map of parts. -/
theorem IsTransportOver.cast {T' : PartTransport ω' β' f} {T : PartTransport ω β f}
    (hT : IsTransportOver hω T' T) {f' : x ⟶ y} (e : f = f') :
    IsTransportOver hω (LanglandsTheory.Hecke.castTransport e T')
      (LanglandsTheory.Hecke.castTransport e T) := by
  subst e
  exact hT

include hβ in
/-- **Paths over those of a transport** are those of a transport. -/
theorem exists_transportOver (T : PartTransport ω β f) (L : partSpace ω' x ⊗ Δ[1] ⟶ M)
    (hL : L ≫ g = operationPointsMap hω _ ▷ Δ[1] ≫ T.path) (h₀ : ι₀ ≫ L = pullback.snd _ _) :
    ∃ T' : PartTransport ω' β' f, T'.path = L ∧ IsTransportOver hω T' T := by
  have e : L ≫ ω' = snd _ _ ≫ partEdge f ≫ nerveMap (SubOperation.toOperation σ) :=
    (show L ≫ ω' = (_ ≫ T.path) ≫ ω by rw [← hL, Category.assoc, hω]).trans
      (by rw [Category.assoc, T.path_toOperation, whiskerRight_snd_assoc])
  refine ⟨⟨pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (ι₁ ≫ L) ?_, L, e, ?_, h₀,
    (pullback.lift_snd _ _ _).symm⟩, rfl, hL⟩
  · rw [Category.assoc, e, ι₁_snd_assoc, ← Category.assoc (SSet.const _) (partEdge f),
      SSet.const_comp _ (partEdge f), yonedaEquiv_symm_app_one, (nerve.edgeMk f).tgt_eq]
    exact (SSet.comp_const _ _).trans (const_nerveMap_toOperation y).symm
  · exact (show L ≫ β' = (_ ≫ T.path) ≫ β by rw [← hL, Category.assoc, hβ]).trans
      (by rw [Category.assoc, T.path_base, whiskerRight_fst_assoc, operationPointsMap_base hω hβ])

include hβ in
/-- **Transports lift** to left fibrations. -/
theorem exists_isTransportOver (hg : leftFibrations g) (T : PartTransport ω β f) :
    ∃ T' : PartTransport ω' β' f, IsTransportOver hω T' T := by
  obtain ⟨L, hL, h₀⟩ := hg.exists_homotopy_lift₀ (operationPointsMap hω _ ▷ Δ[1] ≫ T.path)
    (pullback.snd _ _) (by rw [ι₀_comp_assoc, T.ι₀_path, operationPointsMap_snd])
  obtain ⟨T', -, hT⟩ := exists_transportOver hβ T L hL h₀
  exact ⟨T', hT⟩

include hβ in
/-- **Transports on a space that is constant along them** are strict base changes. -/
theorem exists_transportOver_of_isConstantAlong (T : PartTransport ω β f)
    (hT : IsConstantAlong g T.path) :
    ∃ T' : PartTransport ω' β' f, IsTransportOver hω T' T ∧
      IsPullback (operationPointsMap hω _) T'.target T.target (operationPointsMap hω _) := by
  obtain ⟨t, L, hL, h₀, h₁, sq⟩ := hT.exists_transport hω T.ι₀_path T.ι₁_path
  obtain ⟨T', rfl, hT'⟩ := exists_transportOver hβ T L hL h₀
  obtain rfl : T'.target = t := pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (T'.ι₁_path.symm.trans h₁)
  exact ⟨T', hT', sq⟩

include hβ in
/-- **Composites lift** to left fibrations. -/
theorem IsTransportOver.exists_isComposite (hg : leftFibrations g) {T' : PartTransport ω' β' f}
    {T : PartTransport ω β f} (hT : IsTransportOver hω T' T) {U' : PartTransport ω' β' h}
    {U : PartTransport ω β h} (hU : IsTransportOver hω U' U) {V : PartTransport ω β (f ≫ h)}
    (hV : PartTransport.IsComposite T U V) :
    ∃ V' : PartTransport ω' β' (f ≫ h), IsTransportOver hω V' V ∧
      PartTransport.IsComposite T' U' V' := by
  obtain ⟨-, L, hLω, hLβ, hL₂, hL₀, hL₁⟩ := hV
  let m := operationPointsMap hω ((SubOperation.toOperation σ).obj x)
  obtain ⟨L', hL', hL₂', hL₀'⟩ := hg.exists_triangle_lift_one (m ▷ Δ[2] ≫ L) T'.path
    (T'.target ▷ Δ[1] ≫ U'.path) (by rw [hT, whisker_exchange_assoc, hL₂])
    (by
      rw [Category.assoc, hU, whisker_exchange_assoc, hL₀, ← comp_whiskerRight_assoc, hT.target,
        comp_whiskerRight_assoc])
    (by rw [T'.ι₁_path, ι₀_comp_assoc, U'.ι₀_path])
  obtain ⟨V', hV', hV⟩ := exists_transportOver hβ V (partSpace ω' x ◁ stdSimplex.δ 1 ≫ L')
    (by rw [Category.assoc, hL', whisker_exchange_assoc, hL₁])
    (by
      rw [ι₀_whiskerLeft_δ_triangleVertex_assoc]
      refine Eq.trans ?_ T'.ι₀_path
      rw [← hL₂', ι₀_whiskerLeft_δ_triangleVertex_assoc]
      rfl)
  refine ⟨V', hV, pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_, L', ?_, ?_, hL₂',
    hL₀', hV'.symm⟩
  · rw [← V'.ι₁_path, hV', Category.assoc, ← U'.ι₁_path, ← ι₁_comp_assoc,
      ι₁_whiskerLeft_δ_triangleVertex_assoc]
    refine Eq.trans ?_ (congrArg (ι₁ ≫ ·) hL₀')
    rw [ι₁_whiskerLeft_δ_triangleVertex_assoc]
    rfl
  · exact (show L' ≫ ω' = (_ ≫ L) ≫ ω by rw [← hL', Category.assoc, hω]).trans
      (by rw [Category.assoc, hLω, whiskerRight_snd_assoc])
  · exact (show L' ≫ β' = (_ ≫ L) ≫ β by rw [← hL', Category.assoc, hβ]).trans
      (by rw [Category.assoc, hLβ, whiskerRight_fst_assoc, operationPointsMap_base hω hβ])

include hβ in
/-- **Cylinders lift** to left fibrations. -/
theorem IsTransportOver.exists_isCylinder (hg : leftFibrations g) {T' U' : PartTransport ω' β' f}
    {T U : PartTransport ω β f} (hT : IsTransportOver hω T' T) (hU : IsTransportOver hω U' U)
    {r : partSpace ω x ⊗ (Δ[1] : SSet.{u}) ⟶ partSpace ω y}
    (hr : PartTransport.IsCylinder T U r) :
    ∃ r' : partSpace ω' x ⊗ (Δ[1] : SSet.{u}) ⟶ partSpace ω' y,
      r' ≫ operationPointsMap hω _ = operationPointsMap hω _ ▷ Δ[1] ≫ r ∧
        PartTransport.IsCylinder T' U' r' := by
  obtain ⟨r₀, r₁, hrβ, H, hHω, hHβ, H₀, H₁, P₀, P₁⟩ := hr
  let m := operationPointsMap hω ((SubOperation.toOperation σ).obj x)
  obtain ⟨H', hH', H₀', P₀', P₁'⟩ := exists_lift_between hg (m ▷ Δ[1] ▷ Δ[1] ≫ H)
    (fst _ _ ≫ pullback.snd _ _) T'.path U'.path
    (by
      rw [Category.assoc, ← operationPointsMap_snd hω, ι₀_comp_assoc, H₀, whiskerRight_fst_assoc])
    (by rw [hT, ← comp_whiskerRight_assoc, ι₀_comp, comp_whiskerRight_assoc, P₀])
    (by rw [hU, ← comp_whiskerRight_assoc, ι₁_comp, comp_whiskerRight_assoc, P₁])
    (by rw [T'.ι₀_path, ι₀_fst_assoc]) (by rw [U'.ι₀_path, ι₁_fst_assoc])
  have e : H' ≫ ω' = snd _ _ ≫ partEdge f ≫ nerveMap (SubOperation.toOperation σ) :=
    (show H' ≫ ω' = (_ ≫ H) ≫ ω by rw [← hH', Category.assoc, hω]).trans
      (by rw [Category.assoc, hHω, whiskerRight_snd_assoc])
  have eβ : H' ≫ β' = fst _ _ ≫ fst _ _ ≫ partSpace.base ω' β' x :=
    (show H' ≫ β' = (_ ≫ H) ≫ β by rw [← hH', Category.assoc, hβ]).trans
      (by rw [Category.assoc, hHβ, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
        operationPointsMap_base hω hβ])
  let r' : partSpace ω' x ⊗ (Δ[1] : SSet.{u}) ⟶ partSpace ω' y :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (ι₁ ≫ H') (by
      rw [Category.assoc, e, ι₁_snd_assoc, ← Category.assoc (SSet.const _) (partEdge f),
        SSet.const_comp _ (partEdge f), yonedaEquiv_symm_app_one, (nerve.edgeMk f).tgt_eq]
      exact (SSet.comp_const _ _).trans (const_nerveMap_toOperation y).symm)
  have hr' : r' ≫ pullback.snd _ _ = ι₁ ≫ H' := pullback.lift_snd _ _ _
  refine ⟨r', pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_,
    pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_,
    pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_, ?_, H', e, eβ, H₀', hr'.symm,
    P₀', P₁'⟩
  · rw [Category.assoc, operationPointsMap_snd, reassoc_of% hr', hH', Category.assoc, ← H₁,
      ι₁_comp_assoc]
  · rw [Category.assoc, hr', ← T'.ι₁_path, ← P₀', ← ι₁_comp_assoc]
  · rw [Category.assoc, hr', ← U'.ι₁_path, ← P₁', ← ι₁_comp_assoc]
  · exact (pullback.lift_snd_assoc _ _ _ β').trans
      (by rw [Category.assoc, eβ, ι₁_fst_assoc])

end SatakeTheory

end
