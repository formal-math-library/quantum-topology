/-
The localised skein algebra of links and the official localized skein algebra.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Class
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Regular.Main
import Canon.Bridge.Proofs.MullerSkein.EdgeClassIff
import Canon.Bridge.Proofs.MullerSkein.Main
import Canon.Lemmas.Links3.Proofs.Skein.BoundaryCurve
import Canon.Other.Proofs.Lemmas.Skein.LocalizedSkein
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.BoundaryStrip

/-!
# The localised skein algebra

`Canon.MarkedSurface.LocalizedSkeinAlgebra` inverts the classes of the links that are boundary
curves; `Skein.MullerSkein.localizedSkeinAlgebra` inverts the classes of the bands over official
boundary curves.  On a triangulated surface with its marked points on the boundary the isomorphism
of the two skein algebras sends the classes of one kind to those of the other, up to powers of
`v = q ^ (1 / 2)`, since both are the classes of the boundary edges.  So it extends to an
isomorphism of the two localised algebras.

## Main results

* `Published3.Links.LocalizedSkein.exists_algEquiv_localizedSkeinAlgebra`
-/

noncomputable section

open Set
open scoped Manifold

namespace Published3.Links.LocalizedSkein

open Canon.MarkedSurface Skein.MullerSkein Skein.MullerSkein.IsQuantumBracelet
open Manifold.Orientation (ofOther)

section Universal

variable {R A B : Type*} [CommRing R] [Semiring A] [Algebra R A] [Ring B] [Algebra R B] {s : Set A}

/-- The chosen elements become units in the universal localization. -/
lemma isUnit_localizationHom {a : A} (ha : a ∈ s) : IsUnit (localizationHom (R := R) s a) :=
  ⟨⟨localizationHom (R := R) s a, RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (.inr ⟨a, ha⟩)),
    ((map_mul _ _ _).symm.trans
      (RingQuot.mkAlgHom_rel R (LocalizationRel.mul_inv ⟨a, ha⟩))).trans (map_one _),
    ((map_mul _ _ _).symm.trans
      (RingQuot.mkAlgHom_rel R (LocalizationRel.inv_mul ⟨a, ha⟩))).trans (map_one _)⟩, rfl⟩

/-- A homomorphism that makes the chosen elements units extends to the universal localization. -/
lemma exists_extension (f : A →ₐ[R] B) (hf : ∀ a ∈ s, IsUnit (f a)) :
    ∃ g : RingQuot (LocalizationRel (R := R) s) →ₐ[R] B, ∀ a, g (localizationHom s a) = f a := by
  refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim f fun x => ↑(hf x.1 x.2).unit⁻¹),
    ?_⟩, fun a => (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩
  rintro x y (⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨r, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ |
    ⟨a, rfl, rfl⟩) <;> simp

/-- A homomorphism of the universal localization is determined by its values on the algebra. -/
lemma extension_ext {g g' : RingQuot (LocalizationRel (R := R) s) →ₐ[R] B}
    (h : ∀ a, g (localizationHom s a) = g' (localizationHom s a)) : g = g' := by
  refine RingQuot.ringQuot_ext' R g g' (FreeAlgebra.hom_ext (funext fun z => ?_))
  rcases z with a | x
  · exact h a
  · have h1 := congrArg g (RingQuot.mkAlgHom_rel R (LocalizationRel.inv_mul x))
    have h2 := congrArg g' (RingQuot.mkAlgHom_rel R (LocalizationRel.mul_inv x))
    rw [map_mul, map_mul, map_one, map_one] at h1 h2
    exact left_inv_eq_right_inv h1 ((congrArg (· * _) (h x.1)).trans h2)

end Universal

variable {M : Canon.MarkedSurface} {TT : Canon.IdealTriangulation M} {i : Fin TT.numEdges}
  {L : Link M}

/-- The lamination of a link on an edge. -/
def edgeLamination (hL : TT.IsEdgeLink i L) : IntegerLamination M where
  toCurveDiagram := L.toCurveDiagram
  isIrreducible := hL.1.2.1
  weight _ := 1
  weight_pos _ := one_pos
  not_isotopic j k hjk := absurd (Fin.ext (by have := hL.1.1; omega)) hjk

/-- The curve of this lamination, with simultaneous ends, is a link on the same edge. -/
lemma isEdgeLink_componentLink (hL : TT.IsEdgeLink i L) (j : Fin (edgeLamination hL).numCurves) :
    TT.IsEdgeLink i ((edgeLamination hL).componentLink j) :=
  TT.isEdgeLink_of_isArcHomotopic rfl
    (fun a b s hs t ht e => ⟨Subsingleton.elim (α := Fin 1) a b, (hL.1.2.1.1 j j s hs t ht e).2⟩)
    (fun _ => ⟨(hL.1.2.2 j).1, fun _ => rfl⟩) fun _ => hL.2 j

/-- The class of a boundary curve is, up to a power of `v`, an official class of a boundary
curve. -/
theorem exists_mem_boundaryCurveClasses (TT : Canon.IdealTriangulation M) (hM : M.BoundaryMarked)
    {R : Type*} [CommRing R] {v : Rˣ}
    (ψ : MullerAlgebra M R v →ₐ[R]
      Skein.MullerSkein (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2))
    (hψ : ∀ L, ψ (MullerAlgebra.mk R v L) = liftValue hM (ofOther M.orientation) v L)
    (hL : L.IsBoundaryCurve) :
    ∃ x ∈ boundaryCurveClasses (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2),
      ∃ n : ℤ, ψ (MullerAlgebra.mk R v L) = ((v ^ n : Rˣ) : R) • x := by
  obtain ⟨i, L', n, hi, hL', e⟩ := TT.exists_isEdgeLink_of_isBoundaryCurve hM hL R v
  let j : Fin (edgeLamination hL').numCurves := ⟨0, hL'.1.1.symm ▸ one_pos⟩
  obtain ⟨γ, η, r, T, himg, hT⟩ := (edgeLamination hL').exists_isBandOver hM j
  have harc : (edgeLamination hL').isArc j = true := (hL'.1.2.2 j).1
  obtain ⟨hpar, g, d, hg, hgI, hge, hgγ, -⟩ :=
    IntegerLamination.exists_reparam_arc hM harc hT himg
  obtain ⟨hγ, -, -, -, hγb⟩ := core_of_arcBand hpar
  have hgo : MapsTo g (Ioo 0 1) (Ioo 0 1) := fun t ht => by
    have ht' := Ioo_subset_Icc_self ht
    have hin : γ (g t) ∉ (𝓡∂ 2).boundary M.carrier := by
      rw [hgγ t ht']
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        ((edgeLamination hL').isTransverse.isInteriorPoint (by rw [harc]; exact ht))
    have hmem := hgI.subset (mem_image_of_mem g ht')
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hmem with h | h | h
    exacts [absurd ((hγb _ hmem).2 (.inl h)) hin, absurd ((hγb _ hmem).2 (.inr h)) hin, h]
  have hflip : IsArcHomotopic (fun t => γ (bif d then 1 - t else t)) (L'.curve j) :=
    (IsArcHomotopic.congr_left (BoundaryCurve.isArcHomotopic_comp hγ.continuousOn
      (fun t ht hm => ht.1.ne' (((hγb t (Ioo_subset_Icc_self ht)).1 (hM hm)).resolve_right ht.2.ne))
      hg.continuousOn hgo (m := fun t => bif d then 1 - t else t)
      (by cases d <;> simp only [cond_true, cond_false] <;> fun_prop)
      (fun t ht => by cases d <;> simp [ht.1, ht.2])
      (by simpa [endParam] using hge false) (by simpa [endParam] using hge true))
      fun t ht => (hgγ t ht).symm).symm
  obtain ⟨b, hb⟩ : ∃ b : Bool, IsArcHomotopic γ fun t => TT.edge i (bif b then 1 - t else t) := by
    obtain ⟨b, hb⟩ := hL'.2 j
    have h := hflip.trans hb
    cases d
    · exact ⟨b, h⟩
    · exact ⟨!b, by cases b <;> simpa using h.reverse⟩
  refine ⟨_, ⟨T, γ, η, r, hT, BoundaryCurve.isBoundaryCurve_of_isArcHomotopic TT hM
    ((TT.gluing_isBoundaryEdge_iff i).1 hi) hb, rfl⟩,
    n + selfExponent (ofOther M.orientation) (M.marked : Set M.carrier) γ η, ?_⟩
  rw [e, map_smul, hL'.mk_eq_mk (isEdgeLink_componentLink hL' j) hM v, hψ,
    IntegerLamination.mk_eq_smul_liftValue hM (hasLiftExchange hM v) hT himg, smul_smul,
    ← Units.val_mul, ← zpow_add, add_neg_cancel_right]

/-- An official class of a boundary curve is, up to a power of `v`, the class of a boundary
curve. -/
theorem exists_isBoundaryCurve (TT : Canon.IdealTriangulation M) (hM : M.BoundaryMarked)
    {R : Type*} [CommRing R] {v : Rˣ}
    (ψ : MullerAlgebra M R v →ₐ[R]
      Skein.MullerSkein (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2))
    (hψ : ∀ L, ψ (MullerAlgebra.mk R v L) = liftValue hM (ofOther M.orientation) v L)
    {x : Skein.MullerSkein (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2)}
    (hx : x ∈ boundaryCurveClasses (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2)) :
    ∃ L : Link M, L.IsBoundaryCurve ∧
      ∃ n : ℤ, x = ((v ^ n : Rˣ) : R) • ψ (MullerAlgebra.mk R v L) := by
  obtain ⟨T, γ, η, r, hT, hB, rfl⟩ := hx
  obtain ⟨a, ha, -, -⟩ := exists_isSimpleCurve_of_isBandOver hT
  obtain ⟨rfl, i, hi, b, hγ⟩ := BoundaryCurve.exists_isArcHomotopic_edge TT hM ha hB
  obtain ⟨H, γ', T', hH, hH0, hHM, hγ', hfam, hreg, hT', hiso, -⟩ :=
    exists_regularBands hM (ofOther M.orientation) (a := fun _ : Fin 1 => true) (γ := fun _ => γ)
      ⟨fun _ => ha, fun _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩ (fun _ => hT) M.marked subset_rfl
  obtain ⟨δ, rfl⟩ : ∃ δ, γ' = fun _ => δ := ⟨γ' 0, funext fun k => by rw [Subsingleton.elim k 0]⟩
  have hδγ : IsArcHomotopic δ γ := by
    have hmk : ∀ e, γ (endParam e) ∈ M.marked := ha.end_mem rfl
    refine IsArcHomotopic.symm ⟨fun q => H (projIcc 0 1 zero_le_one q.1) (γ q.2),
      hH.comp_continuousOn (((continuous_projIcc (h := zero_le_one)).comp continuous_fst
        ).continuousOn.prodMk (ha.contMDiffOn.continuousOn.comp continuous_snd.continuousOn
          fun q hq => hq.2)),
      fun t _ => by simp [hH0], fun t _ => by simpa using (hγ' 0 t).symm,
      fun s _ => ⟨hHM _ _ (hmk false), hHM _ _ (hmk true)⟩, fun s _ t ht hm => ?_⟩
    exact ha.notMem_marked hM ht ((H _).injective (hHM _ _ hm) ▸ hm)
  have hcross : ∀ j k : Fin 1, ∀ s ∈ innerDomain true, ∀ t ∈ innerDomain true, δ s = δ t →
      j = k ∧ ∃ m : ℤ, t = s + m := fun j k s hs t ht e =>
    ⟨Subsingleton.elim _ _, (hfam.curve 0).simple s hs t ht e⟩
  let L : Link M :=
    { numCurves := 1
      isArc := fun _ => true
      curve := fun _ => δ
      isTransverse := hfam.isTransverseMulticurve hM hreg
      height := fun _ _ => 0
      continuous_height := fun _ => continuous_const
      periodic_height := fun _ h => absurd h (by simp)
      height_ne := fun j k s hs t ht e hne => absurd (hcross j k s hs t ht e) hne }
  have hL : TT.IsEdgeLink i L := TT.isEdgeLink_of_isArcHomotopic rfl hcross
    (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ => ⟨b, hδγ.trans hγ⟩
  obtain ⟨L₀, hL₀, hB₀⟩ := TT.exists_isEdgeLink_isBoundaryCurve hM hi
  refine ⟨L₀, hB₀, -selfExponent (ofOther M.orientation) (M.marked : Set M.carrier) δ η, ?_⟩
  have hmk : mk (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2) T =
      mk (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2) (T' 0) :=
    congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c (1 : R)))
      (Quot.eqvGen_sound (hiso 0))
  rw [hmk, IntegerLamination.mk_eq_smul_liftValue (X := edgeLamination hL) (i := (0 : Fin 1)) hM
    (hasLiftExchange hM v) (hT' 0) rfl, ← hψ,
    (isEdgeLink_componentLink hL (0 : Fin 1)).mk_eq_mk hL₀ hM v]

/-- **The two localised skein algebras are isomorphic.**  Let `M` be a triangulated surface with its
marked points on the boundary.  The class of a link by its lifts is an isomorphism of the algebra
of links with the official skein algebra at `q = v ^ 2`, and it extends to an isomorphism of the
localised skein algebras. -/
theorem exists_algEquiv_localizedSkeinAlgebra (TT : Canon.IdealTriangulation M)
    (hM : M.BoundaryMarked) {R : Type*} [CommRing R] (v : Rˣ) :
    ∃ (ψ : MullerAlgebra M R v ≃ₐ[R]
        Skein.MullerSkein (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2))
      (Ψ : LocalizedSkeinAlgebra M R v ≃ₐ[R]
        localizedSkeinAlgebra (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2)),
      (∀ L, ψ (MullerAlgebra.mk R v L) = liftValue hM (ofOther M.orientation) v L) ∧
      ∀ x, Ψ (MullerAlgebra.toLocalized R v x) = toLocalizedSkeinAlgebra
        (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2) (ψ x) := by
  obtain ⟨ψ₀, hbij, hψ⟩ := TT.exists_bijective_algHom_liftValue hM v
  let ψ := AlgEquiv.ofBijective ψ₀ hbij
  let ι := toLocalizedSkeinAlgebra (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2)
  have h1 : ∀ L : Link M, L.IsBoundaryCurve → IsUnit ((ι.comp ψ₀) (MullerAlgebra.mk R v L)) := by
    intro L hL
    obtain ⟨x, hx, n, e⟩ := exists_mem_boundaryCurveClasses TT hM ψ₀ hψ hL
    rw [AlgHom.comp_apply, e, map_smul, Algebra.smul_def]
    exact ((v ^ n).isUnit.map _).mul (isUnit_localizationHom hx)
  have h2 : ∀ x ∈ boundaryCurveClasses (ofOther M.orientation)
      (M.marked : Set M.carrier) R (v ^ 2), IsUnit (MullerAlgebra.toLocalized R v (ψ.symm x)) := by
    intro x hx
    obtain ⟨L, hL, n, rfl⟩ := exists_isBoundaryCurve TT hM ψ₀ hψ hx
    rw [map_smul, map_smul, Algebra.smul_def,
      show ψ.symm (ψ₀ (MullerAlgebra.mk R v L)) = MullerAlgebra.mk R v L from ψ.symm_apply_apply _]
    exact ((v ^ n).isUnit.map _).mul (isUnit_toLocalized_boundaryCurve L hL)
  obtain ⟨g, hg⟩ := exists_extension ((MullerAlgebra.toLocalized R v).comp ψ.symm.toAlgHom) h2
  have hlift := liftLocalized_toLocalized (ι.comp ψ₀) h1
  refine ⟨ψ, AlgEquiv.ofAlgHom (liftLocalized (ι.comp ψ₀) h1) g (extension_ext fun x => ?_)
    (localized_algHom_ext fun x => ?_), hψ, hlift⟩
  · exact (congrArg _ (hg x)).trans ((hlift _).trans (congrArg ι (ψ.apply_symm_apply x)))
  · exact (congrArg g (hlift x)).trans ((hg _).trans
      (congrArg (MullerAlgebra.toLocalized R v) (ψ.symm_apply_apply x)))

end Published3.Links.LocalizedSkein
