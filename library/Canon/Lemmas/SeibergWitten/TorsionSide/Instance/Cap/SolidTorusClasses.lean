/-
The classes of the zeros of the solid torus of a filling, and their series.
-/
import Canon.Lemmas.GroupRing.ConeSeries.HalfLine
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Winding
import Canon.Lemmas.SeibergWitten.SolidTorus.End.FieldDegree
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SolidTorusPieceCover
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum

/-!
# The classes of the zeros of the solid torus

Read through the cover of the piece of a filling the field of degree `k` of the solid torus has
the degree `δ (2 k + 1) / 2` against the coordinate of the core, for one sign `δ`.  So the
classes of zeros of these degrees, against the core as centre, fill the half line from the core's
zero or from its negative, and the core less one kills their series, with one weight `σ`, to
`-δ σ`.

## Main results

* `SeibergWitten.TorsionSide.TorusFilling.exists_capDegree`: the degrees.
* `SeibergWitten.TorsionSide.TorusFilling.seriesAction_mapSeries_capClasses`: the series.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Module AlgebraicTopology AddMonoidAlgebra GroupRing CircleLattice
  SeibergWitten.SolidTorus SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten.TorsionSide.TorusFilling

attribute [local instance] finrank_real_complex_fact'

variable {E N : TorusManifold} (f : TorusFilling E N) {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}

/-- **The degrees against the coordinate of the core**: one sign times the odd halves, that of
the turn about the core. -/
theorem exists_capDegree (hA : IsCapCoordinates A) :
    ∃ δ : ℤˣ, 0 < ((δ : ℤ) : ℝ) * A (Pi.single 0 1) 0 ∧ ∀ (b : Basis (Fin 1) ℤ f.solidPiece.H), b 0 = f.solidPieceCore →
      ∀ {q : ℝ → ℝ} {s : ℝ} (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ),
      (∀ σ, 2 ≤ σ → q σ = σ⁻¹) →
      ∀ (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (pieceFrame (𝓡 3) (f.capCover A) q s) univ),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          f.solidPiece.orientation.toFun x) →
      ∀ {e : Fin 3 → f.solidPiece.Field}
        (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {θ},
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ →
      IsWindingHom θ ((b.coord 0).toAddMonoidHom.comp f.solidPiece.classMap) →
      ∀ (k : ℕ) {w : f.solidPiece.Field},
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, w x⟩ : TangentBundle (𝓡 3) f.solidPiece.carrier)) → (∀ x, w x ≠ 0) →
      (∀ y, direction he' w (f.capCover A y) = endDegreeDirection hqs hq s k y) →
      IsTuraevClass.degree f.solidPiece.orientation he' θ w =
        (2 * k + 1) * ((δ : ℤ) : ℝ) / 2 := by
  have hκ := hA.capScale_pos
  have ha := hA.coreTurn_ne_zero
  set a : ℝ := A (Pi.single 0 1) 0 / capScale A
  have hδ : ∃ δ : ℤˣ, 0 < ((δ : ℤ) : ℝ) * A (Pi.single 0 1) 0 ∧
      a * capLength A = ((δ : ℤ) : ℝ) := by
    simp only [a, capLength]
    rcases lt_or_gt_of_ne ha with h | h
    · refine ⟨-1, by simpa using h, ?_⟩
      rw [abs_of_neg h]
      push_cast
      field_simp
    · refine ⟨1, by simpa using h, ?_⟩
      rw [abs_of_pos h]
      push_cast
      field_simp
  obtain ⟨δ, hδa, hδ⟩ := hδ
  refine ⟨δ, hδa, fun b hb q s hqs hq hq2 he ho e he' θ hθ hw k w hws hw0 hdir => ?_⟩
  obtain ⟨F, hFs, hFw, hFΦ⟩ := f.exists_capCircleMap hA b hb
  have hΦ := f.isSolidTorusCover_capCover hA
  have hK := hΦ.isCompact_pieceExhaustion_le (0 : ℝ)
  have h2 : ∀ x ∉ {x | pieceExhaustion (f.capCover A) x ≤ 0}, direction he' w x 2 = 0 :=
    fun x hx => by
      obtain ⟨u, -, hu, rfl⟩ := hΦ.exists_endMap_eq_of_lt (s := s) le_rfl (not_le.1 hx)
      rw [hdir, endDegreeDirection_endMap hqs hq hu.le]
      rfl
  have hcp : PreconnectedSpace f.solidPiece.carrier := f.preconnectedSpace_solidPiece
  have hcn : ConnectedSpace f.solidPiece.carrier := ⟨⟨f.capCover A 0⟩⟩
  have hlq : LocallyPathConnectedSpace f.solidPiece.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) f.solidPiece.carrier
  have hpc : PathConnectedSpace f.solidPiece.carrier :=
    pathConnectedSpace_iff_connectedSpace.2 hcn
  rw [degree_eq_of_isWindingHom f.solidPiece.orientation he ho he' hws hw0 hK h2 hθ hFs hw hFw,
    hΦ.degree_endDegreeDirection hqs hq hq2 he hFs hFΦ f.solidPiece.orientation ho he' k hws hw0
      hdir, hδ]

/-- **The series of the classes.**  Zeros of these degrees with one weight, pushed forward. -/
theorem seriesAction_mapSeries_capClasses {G : Type*} [AddCommGroup G] (φ : f.solidPiece.H →+ G)
    (hφ : ∀ n : ℕ, n • φ f.solidPieceCore = 0 → n = 0) {b : Basis (Fin 1) ℤ f.solidPiece.H}
    (hb : b 0 = f.solidPieceCore) (d : f.solidPiece.Data b) {p : ℕ → d.Zero} (hp : Bijective p)
    {δ : ℤˣ} (hdeg : ∀ k, d.degree (d.zeroField (p k)) 0 = (2 * k + 1) * ((δ : ℤ) : ℝ) / 2)
    {sg : d.Zero → ℤ} {σ : ℤ} (hsg : ∀ z, sg z = σ) :
    seriesAction (single (φ f.solidPieceCore) 1 - 1)
        (mapSeries (fun z => φ (d.relClass f.solidPieceCore z)) sg) =
      ⇑(single (0 : G) (-(δ : ℤ) * σ)).coeff := by
  have hcls : ∀ k, φ (d.relClass f.solidPieceCore (p k)) =
      round ((2 * k + 1) * ((δ : ℤ) : ℝ) / 2 - 1 / 2) • φ f.solidPieceCore := fun k => by
    rw [TorusManifold.Data.relClass, TorusManifold.Data.fieldClass, Fin.sum_univ_one, hdeg, hb,
      map_zsmul, ← hb, Basis.coord_apply, Basis.repr_self]
    simp
  rcases Int.units_eq_one_or δ with rfl | rfl
  · rw [seriesAction_mapSeries_halfLine (t := (0 : G)) hφ hp (fun n => ?_) hsg]
    · simp
    · rw [hcls, zero_add, show ((2 * n + 1) * (((1 : ℤˣ) : ℤ) : ℝ) / 2 - 1 / 2) =
          (((n : ℤ)) : ℝ) by push_cast; ring, round_intCast, natCast_zsmul]
  · rw [seriesAction_mapSeries_halfLine_neg (t := -φ f.solidPieceCore) hφ hp (fun n => ?_) hsg]
    · simp
    · rw [hcls, show ((2 * n + 1) * (((-1 : ℤˣ) : ℤ) : ℝ) / 2 - 1 / 2) =
          ((-(n + 1 : ℤ) : ℤ) : ℝ) by push_cast; ring, round_intCast, neg_smul, add_smul,
        natCast_zsmul, one_smul, smul_neg]
      abel

end SeibergWitten.TorsionSide.TorusFilling

end
