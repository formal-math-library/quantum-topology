import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarBandSide
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarPeripheral
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.ShellHom
import Canon.Other.Proofs.Lemmas.Topology.LoopClass

/-!
# The cores of a cut system in the group of two elements

On a surface of genus `g` the cores of `g` bands with connected complement have independent
classes modulo two: a homomorphism of the fundamental group to the group of two elements is
determined by its values on the cores and on loops crossing the bands, so all values occur.

## Main results

* `Canon.PlanarModel.isLoopClass_endWord`: the element of an end is a class of its band's core;
* `Canon.exists_homTwo_coreValues`: the classes of the cores are independent.
-/

noncomputable section

open Set Function Topology
open scoped Manifold unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

open AxisPunctures

/-- A class of an edge of a band is one of its core. -/
theorem IsLoopClass.bandEdge_height {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {b : ℝ × ℝ → M} (hb : IsAnnularBand (𝓡 2) b)
    {x : M} {a : FundamentalGroup M x} {u : ℝ} (h : IsLoopClass a (cls (bandEdge hb u))) (v : ℝ) :
    IsLoopClass a (cls (bandEdge hb v)) := by
  refine h.trans_loop (cls (bandSeg hb u v)) ?_
  rw [← bandEdge_trans_bandSeg hb u v, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

/-- The plane without punctures of a planar model is path connected. -/
theorem PlanarModel.pathConnectedSpace_complement {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {g n : ℕ}
    {e : Fin g → ℝ × ℝ → S} (M : PlanarModel e n) (hc : IsConnected (coreCompl e)) :
    PathConnectedSpace (complement n) := by
  have := isConnected_iff_connectedSpace.1 hc
  have : ConnectedSpace (complement n) :=
    M.homeomorph.symm.surjective.connectedSpace M.homeomorph.symm.continuous
  exact isPathConnected_iff_pathConnectedSpace.1
    (isOpen_complement.isConnected_iff_isPathConnected.1
      (isConnected_iff_connectedSpace.2 this))

variable {S : ClosedOrientedManifold 2} {g n : ℕ} {e : Fin g → ℝ × ℝ → S.carrier}

/-- In the surface the element of an end is a class of the core of the band at this end. -/
theorem PlanarModel.isLoopClass_endWord (M : PlanarModel e n)
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hc : IsConnected (coreCompl e))
    (k : Fin g × Bool) :
    IsLoopClass (M.hom (endWord (M.endEquiv k))) (cls (bandEdge (he k.1) 0)) := by
  have := M.pathConnectedSpace_complement hc
  have hr : M.radius / 2 < M.radius := half_lt_self M.radius_pos
  obtain ⟨w⟩ := PathConnectedSpace.joined (base n)
    (endPt (M.endEquiv k) (half_pos M.radius_pos) (M.radius_mul_le hr))
  obtain ⟨h, hh⟩ := exists_tie_endCircle_eq_conj (M.endEquiv k) (half_pos M.radius_pos)
    (M.radius_mul_le hr) (cls w)
  have e1 : endWord (M.endEquiv k) = h⁻¹ * tie (cls w)
      (cls (endCircle (M.endEquiv k) (half_pos M.radius_pos) (M.radius_mul_le hr))) * h := by
    rw [hh]; group
  rw [e1, map_mul, map_mul, map_inv, M.hom_tie_endCircle he k (half_pos M.radius_pos) hr]
  set v := ((cls w).map M.chart).cast rfl (M.chart_endPt k (half_pos M.radius_pos) hr).symm
  have h0 : IsLoopClass (tie v (cls (bandEdge (he k.1) (coreSide k.2 * (M.radius / 2)))) ^
      ((M.sign k : ℤ))) (cls (bandEdge (he k.1) 0)) := by
    have h1 : IsLoopClass (tie v (cls (bandEdge (he k.1) (coreSide k.2 * (M.radius / 2)))))
        (cls (bandEdge (he k.1) (coreSide k.2 * (M.radius / 2)))) := ⟨v, .inl rfl⟩
    rcases Int.units_eq_one_or (M.sign k) with hs | hs
    · rw [hs, Units.val_one, zpow_one]; exact h1.bandEdge_height _ 0
    · rw [hs, Units.val_neg, Units.val_one, zpow_neg_one]; exact h1.inv.bandEdge_height _ 0
  simpa using h0.conj (M.hom h)⁻¹

/-- Homomorphisms to the group of two elements take any values on the cores. -/
theorem exists_homTwo_coreValues [ConnectedSpace S.carrier]
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hd : Pairwise (Disjoint on fun i => range (e i)))
    (hc : IsConnected (coreCompl e)) (hS : homTwoCard S.carrier = 2 ^ (2 * g)) (hn : n + 1 = 2 * g)
    (x : S.carrier) (k₀ : Fin g) :
    ∃ ψ : FundamentalGroup S.carrier x →* Multiplicative (ZMod 2), ∀ k a,
      IsLoopClass a (cls (bandEdge (he k) 0)) →
        ψ a = if k = k₀ then Multiplicative.ofAdd 1 else 1 := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨M, -⟩ := exists_planarModel he hd hc hS
    (Fintype.equivOfCardEq (by simp [hn, mul_comm]) : Fin g × Bool ≃ Option (Fin n))
  set y := M.chart (base n)
  have hy : y ∈ coreCompl e := M.mapsTo_toFun (base n).2
  have hP := ((isOpen_coreCompl he).isConnected_iff_isPathConnected).1 hc
  choose w hw using fun (i : Fin g) (b : Bool) => hP.joinedIn y hy (e i (0, coreSide b * 1))
    (apply_mem_coreCompl he hd i (q := (0, coreSide b * 1)) (by simp [coreSide_ne_zero]))
  have hgen := closure_crossings_eq_top he hd hc hy one_pos w hw
  let cross : Fin g → FundamentalGroup S.carrier y := fun i => FundamentalGroup.fromPath
    (((cls (w i false)).trans (cls (bandSeg (he i) (coreSide false * 1) (coreSide true * 1)))).trans
      (cls (w i true)).symm)
  choose core hcore using fun i => exists_isLoopClass y (cls (bandEdge (he i) 0))
  let A := Multiplicative (ZMod 2)
  have hA : ∀ a : A, a * a = 1 := by decide
  let v : (FundamentalGroup S.carrier y →* A) → (Fin g → A) × (Fin g → A) :=
    fun ψ => (fun i => ψ (core i), fun i => ψ (cross i))
  have hinj : Injective v := fun ψ ψ' h => by
    have hend : ∀ l, ψ (M.hom (endWord l)) = ψ' (M.hom (endWord l)) := fun l => by
      have h1 := M.isLoopClass_endWord he hc (M.endEquiv.symm l)
      rw [Equiv.apply_symm_apply] at h1
      rw [h1.hom_eq hA (hcore _) ψ, h1.hom_eq hA (hcore _) ψ']
      exact congrFun (congrArg Prod.fst h) _
    have hhom : ψ.comp M.hom = ψ'.comp M.hom := by
      have hfree : (ψ.comp M.hom).comp (FreeGroup.lift (lasso n)) =
          (ψ'.comp M.hom).comp (FreeGroup.lift (lasso n)) :=
        FreeGroup.ext_hom _ _ fun j => by
          simpa [endWord] using hend (some j)
      exact MonoidHom.ext fun a => by
        obtain ⟨c, rfl⟩ := (bijective_lift_lasso n).2 a
        exact DFunLike.congr_fun hfree c
    refine MonoidHom.eq_of_eqOn_dense hgen ?_
    rintro a (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · induction c using Path.Homotopic.Quotient.ind with | mk c => ?_
      obtain ⟨d, hd'⟩ := M.mem_range_hom_iff.2
        ⟨c.map continuous_subtype_val, fun t => (c t).2, rfl⟩
      rw [show FundamentalGroup.map _ _ (cls c) = FundamentalGroup.fromPath
        (cls (c.map continuous_subtype_val)) from rfl, ← hd']
      exact DFunLike.congr_fun hhom d
    · exact congrFun (congrArg Prod.snd h) i
  have hsurj : Surjective v := by
    have : Finite (FundamentalGroup S.carrier y →* A) := Finite.of_injective v hinj
    refine ((Nat.bijective_iff_injective_and_card v).2 ⟨hinj, ?_⟩).2
    rw [← homTwoCard_eq y, hS]
    simp [A, Nat.card_eq_fintype_card, two_mul, pow_add]
  obtain ⟨ψ, hψ⟩ := hsurj (fun i => if i = k₀ then Multiplicative.ofAdd 1 else 1, 1)
  let f := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x y)
  refine ⟨ψ.comp f.toMonoidHom, fun k a ha => ?_⟩
  change ψ (f a) = _
  rw [(ha.base _).hom_eq hA (hcore k) ψ]
  exact congrFun (congrArg Prod.fst hψ) k

end Canon
