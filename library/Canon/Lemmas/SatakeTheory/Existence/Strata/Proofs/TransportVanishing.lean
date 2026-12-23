import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ZeroProducts
import Canon.Lemmas.SatakeTheory.Existence.Haar.TensorClasses
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelLoci
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TransportFormula

/-!
# Transport of sheaves keeps vanishing over a locus

Let `S` be cut out in `W` with complementary locus `O`, and let a sheaf on a prestack over `W_dR`
have no homology over `O`.  Maps out of it are then maps over `S`, so a push-forward of it is a
retract of its part supported on `S` and has no homology over `O` either.  As transport along an
operator is pullback to the points over the operation, tensor product and push-forward, it keeps
vanishing over a locus.

## Main results

* `SatakeTheory.Tori.AcyclicOver.leftAdjoint_obj`: push-forward;
* `SatakeTheory.isZero_sheafPullback_of_isPointwiseTensorOf`: tensor products;
* `SatakeTheory.acyclicOver_sheafTransport`: transport.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite CartesianMonoidalCategory MonoidalCategory
  DerivedGeometry InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsTheory
  SymmetricMonoidalInfinityCategory LanglandsStatement
open DerivedGeometry.ClassicalPrestack (deRham)
open DerivedGeometry.Prestack LanglandsTheory.Kashiwara
open SatakeTheory.Tori (AcyclicOver restrictTo)

noncomputable section

namespace SatakeTheory

/-- A map to a value of a left adjoint has a section if its image under the right adjoint is
invertible after a functor that is bijective on the maps out of the object. -/
theorem exists_section_of_isIso_map {C D D' : Type*} [Category* C] [Category* D] [Category* D']
    {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R) (P : D ⥤ D') {B : D}
    (hB : ∀ G, Function.Bijective fun f : B ⟶ G => P.map f) {N : C} (f : N ⟶ L.obj B)
    (hf : IsIso (P.map (R.map f))) : ∃ s, s ≫ f = 𝟙 (L.obj B) := by
  obtain ⟨s, hs⟩ := (hB (R.obj N)).2 (P.map (adj.unit.app B) ≫ inv (P.map (R.map f)))
  refine ⟨(adj.homEquiv B N).symm s, (adj.homEquiv _ _).injective ((hB _).1 ?_)⟩
  simp only at hs
  simp [adj.homEquiv_naturality_right, hs, Adjunction.homEquiv_id]

/-- A retract of a zero object is zero. -/
theorem isZero_of_section {C : Type*} [Category* C] {X Z : C} (hZ : IsZero Z) {i : X ⟶ Z}
    {p : Z ⟶ X} (h : i ≫ p = 𝟙 X) : IsZero X where
  unique_to Y := ⟨⟨⟨i ≫ hZ.to_ Y⟩, fun g => by
    rw [← Category.id_comp g, ← h, Category.assoc, hZ.eq_to (p ≫ g)]
    rfl⟩⟩
  unique_from Y := ⟨⟨⟨hZ.from_ Y ≫ p⟩, fun g => by
    rw [← Category.comp_id g, ← h, ← Category.assoc, hZ.eq_from (g ≫ i)]
    rfl⟩⟩

/-- The projection to one of `n` points drops what the map that merges all of them drops. -/
theorem comp_rho_eq_none {n : ℕ} {P : FinPtd.{u}} (α : P ⟶ FinPtd.of n) (i : Fin n) {j : Fin P.card}
    (h : (α ≫ FinPtd.fold.{u} n) j = none) : (α ≫ FinPtd.rho.{u} n i) j = none := by
  change Option.bind _ _ = none at h ⊢
  rcases e : α j with _ | l
  · rfl
  · simp [e, FinPtd.fold] at h

variable {k : Type u} [Field k] [CharZero k]

section

variable {U V : Prestack k} {W : ClassicalPrestack k} {S O : Set W.obj}

/-- Pullback followed by restriction to a locus factors through the restriction to it. -/
theorem exists_pullback_restrictTo (h : CutOut W S O) (t : U ⟶ deRham W) (φ : V ⟶ U) :
    ∃ F, sheafPullback φ ⋙ restrictTo (φ ≫ t) h = restrictTo t h ⋙ F := by
  let P := subprestack.preimage_closed h.deRhamSet_closed t
  let P' := subprestack.preimage_closed h.deRhamSet_closed (φ ≫ t)
  have hP (x : V.points _⦋0⦌) (hx : x ∈ (Hom.points (φ ≫ t)).app _ ⁻¹' deRhamSet W S) :
      (Hom.points φ).app _ x ∈ (Hom.points t).app _ ⁻¹' deRhamSet W S := hx
  refine ⟨sheafPullback (subprestack.map P φ P' hP), (sheafPullback_comp _ _).symm.trans ?_⟩
  rw [← subprestack.map_ι P φ P' hP]
  exact sheafPullback_comp _ _

/-- **Push-forward keeps vanishing over the complement of a cut-out locus.** -/
theorem Tori.AcyclicOver.leftAdjoint_obj (h : CutOut W S O) {t : U ⟶ deRham W} {φ : V ⟶ U}
    {L : qcohHo.obj (op V) ⥤ qcohHo.obj (op U)} (adj : L ⊣ sheafPullback φ)
    {B : qcohHo.obj (op V)} (hB : AcyclicOver (φ ≫ t) O B) : AcyclicOver t O (L.obj B) := by
  obtain ⟨N, f, hN, hf, -⟩ := Tori.exists_part t h (L.obj B)
  obtain ⟨F, hF⟩ := exists_pullback_restrictTo h t φ
  have hf' : IsIso ((sheafPullback φ ⋙ restrictTo (φ ≫ t) h).map f) := by
    rw [hF]
    exact @Functor.map_isIso _ _ _ _ _ _ F _ hf
  obtain ⟨s, hs⟩ :=
    exists_section_of_isIso_map adj (restrictTo (φ ≫ t) h) (hB.bijective_map h) f hf'
  have hO := subprestack.preimage_closed h.deRhamSet_open_closed t
  exact (isZero_restrict_iff hO _).1 (isZero_of_section ((isZero_restrict_iff hO N).2 hN)
    (((sheafPullback (subprestackMap U hO)).map_comp s f).symm.trans
      ((congrArg _ hs).trans ((sheafPullback (subprestackMap U hO)).map_id _))))

/-- **A tensor product of sheaves is zero along a map when a factor is.** -/
theorem isZero_sheafPullback_of_isPointwiseTensorOf {K : SSet.{u + 1}} {n : ℕ}
    {a : Fin n → (K ⟶ (QCoh U : SSet.{u + 1}))} {x : K ⟶ (QCohTensor U : SSet.{u + 1})}
    {r : Fin n → (K ⊗ Δ[1] ⟶ (QCohTensor U : SSet.{u + 1}))} {b : K ⟶ (QCoh U : SSet.{u + 1})}
    {t : K ⊗ Δ[1] ⟶ (QCohTensor U : SSet.{u + 1})} (h : IsPointwiseTensorOf (qcohProj U) a x r b t)
    (v : K _⦋0⦌) (i : Fin n) (φ : V ⟶ U)
    (hz : IsZero ((sheafPullback φ).obj (hoObj ((a i).app _ v)))) :
    IsZero ((sheafPullback φ).obj (hoObj (b.app _ v))) := by
  have key : ∀ {s : K ⊗ Δ[1] ⟶ (QCohTensor U : SSet.{u + 1})} {e : NFin.{u + 1} _⦋1⦌},
      s ≫ qcohProj U = snd _ _ ≫ SSet.yonedaEquiv.symm e →
        (qcohProj U).app _ (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ s)) = e := by
    intro s e hs
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hs, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
  obtain ⟨h₁, h₂, h₃⟩ := h
  let π : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sheafTensor U).total)
      (x.app _ v) ⟶ ((toSheafColours U).obj (hoObj ((a i).app _ v))).1 :=
    edgeClass (sheafTensor U) (MapEdge.component (r i) (h₁.ι₀_proj i) (h₁.ι₁_proj i) v)
  let m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sheafTensor U).total)
      (x.app _ v) ⟶ ((toSheafColours U).obj (hoObj (b.app _ v))).1 :=
    edgeClass (sheafTensor U) (MapEdge.component t h₂.ι₀_eq h₂.ι₁_eq v)
  have hπ := isStronglyCocartesian_edgeClass (C := sheafTensor U) (FinPtd.rho.{u + 1} n i)
    (MapEdge.component (r i) (h₁.ι₀_proj i) (h₁.ι₁_proj i) v) ((h₁.isCoCartesian i).2 v)
    (key (h₁.isCoCartesian i).1)
  have hm := isStronglyCocartesian_edgeClass (C := sheafTensor U) (FinPtd.fold.{u + 1} n)
    (MapEdge.component t h₂.ι₀_eq h₂.ι₁_eq v) (h₃.2 v) (key h₃.1)
  refine isZero_sheafPullback_of_member φ (A := hoObj ((a i).app _ v)) (M := hoObj (b.app _ v))
    (π := π) (m := m) (isUniversalArrow_of_isStronglyCocartesian hπ)
    (isUniversalArrow_of_isStronglyCocartesian hm) (fun j hj => ?_) hz
  rw [selection_of_isHomLift π hπ.toIsHomLift] at hj
  rw [selection_of_isHomLift m hm.toIsHomLift]
  exact mt (comp_rho_eq_none _ i) hj

end

variable {V : SSet.{u + 1}} {ω : V ⟶ nerve FactorisationOperation.{u + 1}}
  {a : V ⟶ animatedAlgebras k} (hV : leftFibrations (lift ω a))
  [InnerFibration (sheafFamily.proj ω a)] (hq : IsCoCartesianFibration (sheafFamily.proj ω a))
  {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
  (M : ∀ c, OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV f c)
  (hM : ∀ c, IsUniversallyLeftAdjointable (M c).toOutput)

include hM in
/-- **Transport of sheaves keeps vanishing over a locus**: if the sheaf at one input has no homology
over a set of points that contains the inputs of all points with output over the complement of a
cut-out locus, the sheaf at the output has none over this complement. -/
theorem acyclicOver_sheafTransport {W W' : ClassicalPrestack k} {S O : Set W.obj} {O' : Set W'.obj}
    (h : CutOut W S O) (c : Fin Z.index.card) (i : Fin (M c).card)
    (t : colourPrestack hV Z c ⟶ deRham W) (s : colourPrestack hV Y ((M c).input i) ⟶ deRham W')
    (hst : ∀ y : (outputPrestack hV f c).points _⦋0⦌,
      (Hom.points t).app _ ((Hom.points (M c).toOutput).app _ y) ∈ deRhamSet W O →
        (Hom.points s).app _ ((Hom.points ((M c).toInput i)).app _ y) ∈ deRhamSet W' O')
    {A : StableHomotopy (isStableCategory_fibreQCat ω a Y)}
    (hA : AcyclicOver s O' ((colourSheafHo hV Y ((M c).input i)).obj A)) :
    AcyclicOver t O ((colourSheafHo hV Z c).obj ((sheafTransport hq f).obj A)) := by
  obtain ⟨_, _, b, _, hb, L, adj, ⟨e⟩⟩ := exists_sheafTransport_adjunction hV hq M hM c
  obtain ⟨A, rfl⟩ := Truncated.HomotopyCategory.mk_surjective A
  have hO := subprestack.preimage_closed h.deRhamSet_open_closed ((M c).toOutput ≫ t)
  have hb' : AcyclicOver ((M c).toOutput ≫ t) O (hoObj (b.app _ A)) := by
    refine (isZero_restrict_iff hO _).1
      (isZero_sheafPullback_of_isPointwiseTensorOf hb A i _ ((isZero_restrict_iff hO _).2 ?_))
    intro y hy n
    have hv := valueTuple_pullback ((M c).toInput i) ((colourSheaf hV Y ((M c).input i)).app _ A) y
    exact hv.symm ▸ hA _ (hst _ hy) n
  have hO' := subprestack.preimage_closed h.deRhamSet_open_closed t
  exact (isZero_restrict_iff hO' _).1 (((isZero_restrict_iff hO' _).2
    (hb'.leftAdjoint_obj h adj)).of_iso
      ((sheafPullback (subprestackMap _ hO')).mapIso (e.app _)))

end SatakeTheory

end
