/-
The degree on a cut manifold from the degrees and classes of the data of its pieces.
-/
import Canon.Lemmas.Manifold.WindingHomCircle
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Cut
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.FrameChange
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Centre

/-!
# Degrees and classes along a cut

Let connected pieces with data be embedded with disjoint ranges, and let frames of the pieces
which keep the planes of their data far out carry the direction of a field of the manifold to
that of fields of the data.  Then the degree against a class is that class on the pushed degrees
of the pieces; against centres of the pieces, on their pushed classes and half their pushed
centres.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.degree_eq_sum_coord`: a piece.
* `SeibergWitten.TorsionSide.TorusManifold.degree_eq_sum_pieces`: the degree along a cut.
* `SeibergWitten.TorsionSide.TorusManifold.degree_eq_sum_fieldClass`: against centres.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory Module AlgebraicTopology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

/-- The degree against any class in terms of the degrees of a datum. -/
theorem Data.degree_eq_sum_coord {P : TorusManifold} [ConnectedSpace P.carrier] {n : ℕ}
    {b : Basis (Fin n) ℤ P.H} (d : P.Data b) {u : P.Field}
    (hu : IsEndField d.isFrame d.endField u) {θ : P.carrier → ℂ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) {α : P.H →+ ℤ}
    (hα : IsWindingHom θ (α.comp P.classMap)) :
    IsTuraevClass.degree P.orientation d.isFrame θ u = ∑ l, (α (b l) : ℝ) * d.degree u l := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) P.carrier
  have : PathConnectedSpace P.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨K, hK, hKd⟩ := d.exists_compact_direction hu
  have hK2 : ∀ x ∉ K, direction d.isFrame u x 2 = 0 := fun x hx => by
    rw [(hKd x hx).2]
    exact d.direction_two x (hKd x hx).1
  refine degree_eq_sum P.orientation d.isFrame d.orientation_eq d.isFrame hu.contMDiff hu.ne_zero
    hK hK2 d.contMDiff_circleMap d.isWindingHom_circleMap hθ (fun l => α (b l)) ?_
  have hh : ∑ l, α (b l) • (b.coord l).toAddMonoidHom.comp P.classMap = α.comp P.classMap := by
    refine AddMonoidHom.ext fun y => ?_
    conv_rhs => rw [AddMonoidHom.comp_apply, ← b.sum_repr (P.classMap y), map_sum]
    simp [map_zsmul, Basis.coord_apply, mul_comm]
  rw [hh]
  exact hα

variable {M : TorusManifold} {ι : Type} [Fintype ι] {P : ι → TorusManifold}
  [∀ a, ConnectedSpace (P a).carrier]
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} (d : ∀ a, (P a).Data (b a))
  {ψ : ∀ a, C((P a).carrier, M.carrier)}
  {e : Fin 3 → M.Field} {e' : ∀ a, Fin 3 → (P a).Field}

/-- **The degree along a cut** is the class on the pushed degrees of the pieces. -/
theorem degree_eq_sum_pieces
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = M.orientation.toFun x)
    (he' : ∀ a, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e' a) univ)
    (ho' : ∀ a x, (((he' a).toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (P a).orientation.toFun x)
    {L : ∀ a, Set (P a).carrier} (hL : ∀ a, IsCompact (L a))
    (hplane : ∀ a, ∀ x ∉ L a, (d a).isFrame.coeff 2 x (e' a 0 x) = 0 ∧
      (d a).isFrame.coeff 2 x (e' a 1 x) = 0)
    (hψ : ∀ a, ContMDiff (𝓡 3) (𝓡 3) ∞ (ψ a)) (hψo : ∀ a, Topology.IsOpenEmbedding (ψ a))
    (hψp : ∀ a, (P a).orientation.Preserves M.orientation (ψ a))
    (hdisj : Pairwise fun a a' => Disjoint (range (ψ a)) (range (ψ a')))
    {u : M.Field} (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier))) (hu0 : ∀ x, u x ≠ 0)
    {K : Set M.carrier} (hK : IsCompact K) (hu2 : ∀ x ∉ K, direction he u x 2 = 0)
    (hout : ∀ x, (∀ a, x ∉ range (ψ a)) → ∀ᶠ y in 𝓝 x, direction he u y 2 = 0)
    {v : ∀ a, (P a).Field} (hv : ∀ a, IsEndField (d a).isFrame (d a).endField (v a))
    (hdir : ∀ a z, direction (he' a) (v a) z = direction he u (ψ a z))
    {θ : M.carrier → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) {α : M.H →+ ℤ}
    (hα : IsWindingHom θ (α.comp M.classMap)) :
    IsTuraevClass.degree M.orientation he θ u =
      ∑ a, ∑ l, (α (mapH (ψ a) (b a l)) : ℝ) * (d a).degree (v a) l := by
  rw [degree_eq_sum_of_isOpenEmbedding M.orientation he ho (fun a => (P a).orientation) he' hψ hψo
    hψp hdisj hθ hu hu0 hK hu2 hout (fun a => (hv a).contMDiff) (fun a => (hv a).ne_zero) hdir]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨K', hK', hK'2⟩ :=
    exists_isCompact_horizontal_preimage hψo hdisj hK hu2 hout a
  rw [← degree_eq_of_plane (K := L a ∪ K') (P a).orientation (d a).isFrame (d a).orientation_eq
    (he' a) (ho' a) (hθ.comp (hψ a)) (fun z => hα.2.1 (ψ a z)) (hv a).contMDiff (hv a).ne_zero
    ((hL a).union hK') (fun z hz => by rw [hdir]; exact hK'2 z fun h => hz (Or.inr h))
    (fun z hz => (hplane a z fun h => hz (Or.inl h)).1)
    (fun z hz => (hplane a z fun h => hz (Or.inl h)).2)]
  refine (d a).degree_eq_sum_coord (hv a) (hθ.comp (hψ a)) (α := α.comp (mapH (ψ a))) ?_
  exact hα.comp_continuousMap (ψ a)

/-- **The degree along a cut against centres** of the pieces. -/
theorem degree_eq_sum_fieldClass
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = M.orientation.toFun x)
    (he' : ∀ a, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e' a) univ)
    (ho' : ∀ a x, (((he' a).toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (P a).orientation.toFun x)
    {L : ∀ a, Set (P a).carrier} (hL : ∀ a, IsCompact (L a))
    (hplane : ∀ a, ∀ x ∉ L a, (d a).isFrame.coeff 2 x (e' a 0 x) = 0 ∧
      (d a).isFrame.coeff 2 x (e' a 1 x) = 0)
    (hψ : ∀ a, ContMDiff (𝓡 3) (𝓡 3) ∞ (ψ a)) (hψo : ∀ a, Topology.IsOpenEmbedding (ψ a))
    (hψp : ∀ a, (P a).orientation.Preserves M.orientation (ψ a))
    (hdisj : Pairwise fun a a' => Disjoint (range (ψ a)) (range (ψ a')))
    {u : M.Field} (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier))) (hu0 : ∀ x, u x ≠ 0)
    {K : Set M.carrier} (hK : IsCompact K) (hu2 : ∀ x ∉ K, direction he u x 2 = 0)
    (hout : ∀ x, (∀ a, x ∉ range (ψ a)) → ∀ᶠ y in 𝓝 x, direction he u y 2 = 0)
    {v : ∀ a, (P a).Field} (hv : ∀ a, IsEndField (d a).isFrame (d a).endField (v a))
    (hdir : ∀ a z, direction (he' a) (v a) z = direction he u (ψ a z))
    {m : ∀ a, (P a).H} (hm : ∀ a, (P a).IsCentre (m a))
    {θ : M.carrier → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) {α : M.H →+ ℤ}
    (hα : IsWindingHom θ (α.comp M.classMap)) :
    IsTuraevClass.degree M.orientation he θ u =
      α (∑ a, mapH (ψ a) ((d a).fieldClass (m a) (v a))) +
        (α (∑ a, mapH (ψ a) (m a)) : ℝ) / 2 := by
  have hpush : ∀ a (z : (P a).H),
      (α (mapH (ψ a) z) : ℝ) = ∑ l, (α (mapH (ψ a) (b a l)) : ℝ) * (b a).coord l z := fun a z => by
    conv_lhs => rw [← (b a).sum_repr z]
    simp only [map_sum, map_zsmul, smul_eq_mul, Int.cast_sum, Int.cast_mul, Basis.coord_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [degree_eq_sum_pieces d he ho he' ho' hL hplane hψ hψo hψp hdisj hu hu0 hK hu2 hout hv hdir
    hθ hα, map_sum, map_sum, Int.cast_sum, Int.cast_sum, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hpush, hpush, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [IsCentre.coord_fieldClass (hm a) (d a) (hv a) l]
  ring

end SeibergWitten.TorsionSide.TorusManifold

end
