import Canon.Lemmas.LanglandsStatement.Hecke.ModificationPoint
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.FirstOrder.ChartDerivation
import Canon.Lemmas.MainEquivalence.Parabolic.BoundedPositions
import Canon.Lemmas.MainEquivalence.Regular.AdjointValue
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.PositionDegree

/-!
# Positions in terms of frames

Let two torsors with frames become the same over a larger base, where the frames differ by a point
of the group.  The sections of an associated bundle of one of them are sections for the other, up to
functions on the base, when the matrix of the bundle at this point of the group is integral up to
these functions.

## Main results

* `MainEquivalence.smul_rowsImage_le_of_frames`: the sections.
* `ClassicalLanglands.IsAffineModel.act_comp`: frames of a modification of a bundle on a curve.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra

namespace MainEquivalence

variable {k L S K : Type u} [Field k] [CommRing L] [HopfAlgebra k L] [CommRing S] [Algebra k S]
  [CommRing K] [Algebra k K] [Algebra S K] [IsScalarTower k S K] {V V' : AffineTorsor k L S}
  {W : AffineTorsor k L K} [Algebra S W] [IsScalarTower S K W] {n : ℕ} {d : Fin n → Fin n → L}
  {ψ : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) V W}
  {ψ' : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) V' W}

/-- **Sections of torsors with frames** that differ over the larger base by a point of the group. -/
theorem smul_rowsImage_le_of_frames (hd : FDComod.IsComatrix (k := k) d) {s : V.A →ₐ[k] S}
    {s' : V'.A →ₐ[k] S} (hs' : ∀ b, s' (algebraMap S V'.A b) = b)
    {t : W.A →ₐ[k] K} (ht : ∀ b, t (algebraMap K W.A b) = b) {g : Points k L K}
    (h : t.comp ψ.toAlgHom = (IsScalarTower.toAlgHom k S K).comp s)
    (h' : (W.act t g).comp ψ'.toAlgHom = (IsScalarTower.toAlgHom k S K).comp s') {I J : Ideal S}
    (hIJ : ∀ c ∈ I, ∀ a b, ∃ r ∈ J, algebraMap S K r = algebraMap S K c * pointHom g (d a b)) :
    I • ψ.rowsImage d ≤ J • ψ'.rowsImage d := by
  refine Submodule.smul_le.2 fun c hc w hw ↦ ?_
  obtain ⟨v, hv, rfl⟩ := hw
  choose r hr hr' using hIJ c hc
  choose e he using fun b ↦ (AffineTorsor.bijective_comp_rows hd hs').2 (Pi.single b 1)
  have hact (b : K) : W.act t g (algebraMap K W.A b) = b :=
    (W.isAlgebraCoaction.act_algebraMap W.isTorsor.isInvariantOver t _ b).trans (ht b)
  let φ := ψ.toBaseAlgHom.toLinearMap.compLeft (Fin n)
  let φ' := ψ'.toBaseAlgHom.toLinearMap.compLeft (Fin n)
  -- both sides have the same coordinates in the moved frame
  have key : c • φ v = ∑ b, (∑ a, s (v a) * r a b) • φ' (e b) := by
    have h₁ (a : S) {w : Fin n → W.A} (hw : w ∈ W.rows d) : a • w ∈ W.rows d :=
      algebraMap_smul K a w ▸ (W.rows d).smul_mem _ hw
    have h₂ (a : S) (w : W.A) : W.act t g (a • w) = algebraMap S K a * W.act t g w := by
      rw [← algebraMap_smul K a w, Algebra.smul_def, map_mul, hact]
    have h₃ : c • φ v ∈ W.rows d := h₁ c (ψ.comp_mem_rows hv)
    have h₃' : ∑ b, (∑ a, s (v a) * r a b) • φ' (e b) ∈ W.rows d :=
      Submodule.sum_mem _ fun b _ ↦ h₁ _ (ψ'.comp_mem_rows (e b).2)
    refine congrArg Subtype.val ((AffineTorsor.bijective_comp_rows hd hact).1
      (a₁ := ⟨_, h₃⟩) (a₂ := ⟨_, h₃'⟩) (funext fun j ↦ ?_))
    have h₄ (b : Fin n) : W.act t g (φ' (e b) j) = algebraMap S K ((Pi.single b 1 : Fin n → S) j) :=
      (DFunLike.congr_fun h' _).trans (congrArg (algebraMap S K) (congrFun (he b) j))
    have h₅ (a : Fin n) : t (φ v a) = algebraMap S K (s (v a)) := DFunLike.congr_fun h _
    have h₆ : W.act t g (φ v j) = ∑ a, t (φ v a) * pointHom g (d a j) := act_map_row ψ t g hv j
    simp only [Pi.smul_apply, Finset.sum_apply, map_sum, h₂, h₄, h₆, h₅, map_mul, hr',
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, map_one]
      ring
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb.symm, map_zero, mul_zero]
    · simp
  rw [key]
  exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem_smul
    (J.sum_mem fun a _ ↦ J.mul_mem_left _ (hr a b)) ⟨e b, (e b).2, rfl⟩

end MainEquivalence

namespace ClassicalLanglands

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {A : Type u} [CommRing A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)} {f : R →ₐ[k] A}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  {off : MapOver (graphsComplementι (paramTuple x f)) (Q.pullback (offToBase x f)) N}
  {v : AffineRestriction N (discι (paramTuple x f))} {ψ : _} {B K : Type u} [CommRing B]
  [Algebra k B] [CommRing K] [Algebra k K] {e : discRing (paramTuple x f) →ₐ[k] B}
  {e' : puncturedRing (paramTuple x f) →ₐ[k] K} {ι : B →ₐ[k] K}

/-- **Frames of a modification** on a part of the disc and of the bundle on the punctured disc that
differ by a point of the group. -/
theorem IsAffineModel.act_comp (hψ : IsAffineModel off v ψ)
    (hι : ∀ b, e' (algebraMap (discRing (paramTuple x f)) _ b) = ι (e b))
    {s : v.torsor.A →ₐ[k] B} (hs : ∀ b, s (algebraMap _ _ b) = e b)
    {t : (puncturedTorsor x Q f).A →ₐ[k] K} (ht : ∀ b, t (algebraMap _ _ b) = e' b)
    {g : Points k H K}
    (h : lift ((algHomEquivSpec t ≫ complementPoint x Q f) ≫ off.hom)
      (algHomEquivSpec g.val.ofConv) ≫ N.act = algHomEquivSpec ι ≫ algHomEquivSpec s ≫ v.point) :
    ((puncturedTorsor x Q f).act t g).comp ψ.toAlgHom = ι.comp s := by
  refine v.algHom_ext ?_ (AlgHom.ext fun b ↦ ?_)
  · rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc, hψ, ← h,
      SatakeTheory.Tori.lift_act_mapOver, complementPoint, ← Category.assoc (algHomEquivSpec t),
      SatakeTheory.Tori.lift_act_mapOver, (puncturedRestriction x Q f).isModel.lift_act]
    simp only [Category.assoc]
    rfl
  · refine (congrArg ((puncturedTorsor x Q f).act t g) (ψ.map_algebraMap b)).trans ?_
    refine ((puncturedTorsor x Q f).isAlgebraCoaction.act_algebraMap
      (puncturedTorsor x Q f).isTorsor.isInvariantOver t _ _).trans ?_
    exact (ht _).trans ((hι b).trans (congrArg ι (hs b).symm))

end ClassicalLanglands
