import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.DiscChart
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The coordinates of a Seifert decomposition

Off the cores the product has the projection to the base and the coordinate along the fibre; each
tube has the coordinates of its disc and of its core. All are smooth where they are meant, and in
a tube the first two are powers of the last two.

## Main definitions

* `Canon.SeifertDecomposition.regularPart`, `Canon.SeifertDecomposition.projection`,
  `Canon.SeifertDecomposition.fibreCoord`, `Canon.SeifertDecomposition.meridianCoord`,
  `Canon.SeifertDecomposition.longitudeCoord`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.SeifertDecomposition

variable {M : ClosedOrientedManifold 3} (D : SeifertDecomposition M)

instance : Nonempty (StandardCollar.surface D.genus).carrier :=
  inferInstanceAs (Nonempty (HandlebodyProfile.Surface D.genus))

/-- The base less the centres of the charts. -/
def puncturedBase : Set (StandardCollar.surface D.genus).carrier := (range fun i => D.chart i 0)ᶜ

/-- The part of the manifold off the cores. -/
def regularPart : Set M.carrier := D.trivialisation '' (D.puncturedBase ×ˢ univ)

/-- The point of the base under a point off the cores. -/
def projection (x : M.carrier) : (StandardCollar.surface D.genus).carrier :=
  (invFunOn D.trivialisation (D.puncturedBase ×ˢ univ) x).1

/-- The coordinate along the fibre, as a complex number of modulus one. -/
def fibreCoord (x : M.carrier) : ℂ :=
  ((invFunOn D.trivialisation (D.puncturedBase ×ˢ univ) x).2 : ℂ)

/-- The disc coordinate in the tube about a core. -/
def meridianCoord (i : Fin D.count) (x : M.carrier) : ℂ := (invFun (D.tube i) x).2

/-- The coordinate along a core, as a complex number of modulus one. -/
def longitudeCoord (i : Fin D.count) (x : M.carrier) : ℂ := ((invFun (D.tube i) x).1 : ℂ)

variable {p : (StandardCollar.surface D.genus).carrier} {x : M.carrier} {i : Fin D.count}

theorem injOn_puncturedBase : InjOn D.trivialisation (D.puncturedBase ×ˢ univ) := D.injOn

theorem trivialisation_mem (hp : p ∈ D.puncturedBase) (z : Circle) :
    D.trivialisation (p, z) ∈ D.regularPart :=
  ⟨(p, z), ⟨hp, mem_univ _⟩, rfl⟩

theorem projection_trivialisation (hp : p ∈ D.puncturedBase) (z : Circle) :
    D.projection (D.trivialisation (p, z)) = p := by
  rw [projection, D.injOn_puncturedBase.leftInvOn_invFunOn ⟨hp, mem_univ _⟩]

theorem fibreCoord_trivialisation (hp : p ∈ D.puncturedBase) (z : Circle) :
    D.fibreCoord (D.trivialisation (p, z)) = z := by
  rw [fibreCoord, D.injOn_puncturedBase.leftInvOn_invFunOn ⟨hp, mem_univ _⟩]

theorem norm_fibreCoord (x : M.carrier) : ‖D.fibreCoord x‖ = 1 := Circle.norm_coe _

theorem norm_longitudeCoord (i : Fin D.count) (x : M.carrier) : ‖D.longitudeCoord i x‖ = 1 :=
  Circle.norm_coe _

theorem exists_trivialisation_eq (hx : x ∈ D.regularPart) :
    ∃ z : Circle, D.trivialisation (D.projection x, z) = x ∧ D.projection x ∈ D.puncturedBase ∧
      D.fibreCoord x = z := by
  obtain ⟨⟨p, z⟩, hp, rfl⟩ := hx
  exact ⟨z, by rw [D.projection_trivialisation hp.1],
    by rw [D.projection_trivialisation hp.1]; exact hp.1, D.fibreCoord_trivialisation hp.1 z⟩

theorem chart_ne_zero_mem (i : Fin D.count) {z : ℂ} (hz : z ≠ 0) :
    D.chart i z ∈ D.puncturedBase := by
  rintro ⟨k, hk⟩
  rcases eq_or_ne k i with rfl | hki
  · exact hz ((D.isPositiveDiscChart k).injective hk).symm
  · exact Set.disjoint_left.1 (D.disjoint_chart hki) ⟨0, rfl⟩ ⟨z, hk.symm⟩

theorem tube_meridianCoord (hx : x ∈ range (D.tube i)) :
    ∃ z : Circle, D.tube i (z, D.meridianCoord i x) = x ∧ D.longitudeCoord i x = z :=
  ⟨_, invFun_eq hx, rfl⟩

theorem meridianCoord_tube (i : Fin D.count) (z : Circle) (w : ℂ) :
    D.meridianCoord i (D.tube i (z, w)) = w := by
  rw [meridianCoord, leftInverse_invFun (D.isOrientedTube i).isOpenEmbedding.injective]

theorem longitudeCoord_tube (i : Fin D.count) (z : Circle) (w : ℂ) :
    D.longitudeCoord i (D.tube i (z, w)) = z := by
  rw [longitudeCoord, leftInverse_invFun (D.isOrientedTube i).isOpenEmbedding.injective]

/-- In a tube off the core the product coordinates are powers of those of the tube. -/
theorem tube_coordinates (i : Fin D.count) (z : Circle) {w : ℂ} (hw : w ≠ 0) :
    D.tube i (z, w) ∈ D.regularPart ∧
      D.projection (D.tube i (z, w)) =
        D.chart i ((‖w‖ : ℂ) * ((w / ‖w‖) ^ D.p i * (z : ℂ) ^ D.b i)) ∧
      D.fibreCoord (D.tube i (z, w)) = (w / ‖w‖) ^ D.q i * (z : ℂ) ^ D.a i := by
  have hn : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 hw
  let u : Circle := ⟨w / ‖w‖, by simp [Submonoid.unitSphere, hn.ne']⟩
  have he : (‖w‖ : ℂ) * (u : ℂ) = w := by
    show (‖w‖ : ℂ) * (w / ‖w‖) = w
    field_simp [Complex.ofReal_ne_zero.2 hn.ne']
  have h := D.tube_eq i z u ‖w‖ hn
  rw [he] at h
  have hne : (‖w‖ : ℂ) * ((u ^ D.p i * z ^ D.b i : Circle) : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hn.ne') (Circle.coe_ne_zero _)
  have hp := D.chart_ne_zero_mem i hne
  have hu (k l : ℤ) : ((u ^ k * z ^ l : Circle) : ℂ) = (w / ‖w‖) ^ k * (z : ℂ) ^ l :=
    (Circle.coe_mul _ _).trans (congrArg₂ (· * ·) (Circle.coe_zpow u k) (Circle.coe_zpow z l))
  rw [h]
  refine ⟨D.trivialisation_mem hp _, ?_, ?_⟩
  · rw [D.projection_trivialisation hp]
    exact congrArg (fun t => D.chart i (‖w‖ * t)) (hu (D.p i) (D.b i))
  · rw [D.fibreCoord_trivialisation hp]
    exact hu (D.q i) (D.a i)

theorem tube_zero_notMem (i : Fin D.count) (z : Circle) : D.tube i (z, 0) ∉ D.regularPart :=
  D.core_notMem i z

/-- The tubes are disjoint. -/
theorem disjoint_range_tube {i k : Fin D.count} (h : i ≠ k) :
    Disjoint (range (D.tube i)) (range (D.tube k)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨⟨z, w⟩, rfl⟩ ⟨⟨z', w'⟩, e⟩
  by_cases hw : w = 0 <;> by_cases hw' : w' = 0
  · subst hw hw'
    exact Set.disjoint_left.1 (D.disjoint_core h) ⟨z, rfl⟩ ⟨z', e⟩
  · subst hw
    exact D.tube_zero_notMem i z (e ▸ (D.tube_coordinates k z' hw').1)
  · subst hw'
    exact D.tube_zero_notMem k z' (e ▸ (D.tube_coordinates i z hw).1)
  · have h1 := (D.tube_coordinates i z hw).2.1
    rw [← e, (D.tube_coordinates k z' hw').2.1] at h1
    exact Set.disjoint_left.1 (D.disjoint_chart h) ⟨_, h1.symm⟩ ⟨_, rfl⟩

theorem mem_regularPart_iff : x ∈ D.regularPart ↔ ∀ i z, D.tube i (z, 0) ≠ x := by
  refine ⟨fun hx i z e => D.tube_zero_notMem i z (e ▸ hx), fun h => ?_⟩
  have hc := D.cover.symm ▸ mem_univ x
  rcases hc with hc | hc
  · exact hc
  · obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
    exact absurd hz (h i z)

theorem isOpen_regularPart : IsOpen D.regularPart := by
  have e : D.regularPart = (⋃ i, range fun z : Circle => D.tube i (z, 0))ᶜ := by
    ext x
    simp [mem_regularPart_iff]
  rw [e]
  exact (isClosed_iUnion_of_finite fun i => (isCompact_range ((D.isOrientedTube
    i).isOpenEmbedding.continuous.comp (by fun_prop))).isClosed).isOpen_compl

/-- The tube over a disc of the punctured base. -/
def baseTube (D : SeifertDecomposition M) (c : ℂ → (StandardCollar.surface D.genus).carrier)
    (y : Circle × ℂ) : M.carrier :=
  D.trivialisation (c y.2, y.1)

/-- Every point off the cores is in a tube over a small positive disc of the base. -/
theorem exists_baseTube (hx : x ∈ D.regularPart) {O : Set (StandardCollar.surface D.genus).carrier}
    (hO : O ∈ 𝓝 (D.projection x)) :
    ∃ c, IsPositiveDiscChart (StandardCollar.surface D.genus) c ∧
      c 0 = D.projection x ∧ range c ⊆ O ∩ D.puncturedBase ∧
      IsOrientedTube M.orientation (range fun z => D.trivialisation (c 0, z)) (D.baseTube c) ∧
      ∃ z, D.baseTube c (z, 0) = x := by
  obtain ⟨z, hz, hp, -⟩ := D.exists_trivialisation_eq hx
  have hopen : IsOpen D.puncturedBase := (Set.finite_range _).isClosed.isOpen_compl
  obtain ⟨c, hc, hc0, hcr⟩ := exists_isPositiveDiscChart (StandardCollar.surface D.genus)
    (D.projection x) (inter_mem hO (hopen.mem_nhds hp))
  refine ⟨c, hc, hc0, hcr, D.isOrientedTube_trivialisation c hc fun i hi => ?_, z, ?_⟩
  · exact (hcr hi).2 ⟨i, rfl⟩
  · rw [baseTube, hc0, hz]

/-- The product coordinates in such a tube. -/
theorem baseTube_coordinates {c : ℂ → (StandardCollar.surface D.genus).carrier}
    (hc : range c ⊆ D.puncturedBase) (y : Circle × ℂ) :
    D.baseTube c y ∈ D.regularPart ∧ D.projection (D.baseTube c y) = c y.2 ∧
      D.fibreCoord (D.baseTube c y) = y.1 :=
  ⟨D.trivialisation_mem (hc ⟨_, rfl⟩) _, D.projection_trivialisation (hc ⟨_, rfl⟩) _,
    D.fibreCoord_trivialisation (hc ⟨_, rfl⟩) _⟩

theorem contMDiffAt_projection_fibreCoord (hx : x ∈ D.regularPart) :
    ContMDiffAt (𝓡 3) (𝓡 2) ∞ D.projection x ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ D.fibreCoord x := by
  obtain ⟨c, hc, -, hcr, hT, z, hz⟩ := D.exists_baseTube hx univ_mem
  set Φ := hT.isLocalDiffeomorph.toPartialDiffeomorphOfInjective hT.isOpenEmbedding.injective
  have hn : range (D.baseTube c) ∈ 𝓝 x :=
    hT.isOpenEmbedding.isOpen_range.mem_nhds ⟨_, hz⟩
  have hinv : ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (invFun (D.baseTube c)) x :=
    Φ.contMDiffOn_invFun.contMDiffAt hn
  have hsub : range c ⊆ D.puncturedBase := hcr.trans inter_subset_right
  refine ⟨(hc.contMDiff.contMDiffAt.comp x
    (contMDiff_snd.contMDiffAt.comp x hinv)).congr_of_eventuallyEq ?_,
    (((contMDiff_coe_sphere (n := 1)).comp contMDiff_fst).contMDiffAt.comp x
      hinv).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hn] with y hy
    conv_lhs => rw [← invFun_eq hy]
    rw [(D.baseTube_coordinates hsub _).2.1]
    rfl
  · filter_upwards [hn] with y hy
    conv_lhs => rw [← invFun_eq hy]
    rw [(D.baseTube_coordinates hsub _).2.2]
    rfl

theorem contMDiffAt_tubeCoords (hx : x ∈ range (D.tube i)) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (D.meridianCoord i) x ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (D.longitudeCoord i) x := by
  have hT := D.isOrientedTube i
  have hinv : ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (invFun (D.tube i)) x :=
    (hT.isLocalDiffeomorph.toPartialDiffeomorphOfInjective
      hT.isOpenEmbedding.injective).contMDiffOn_invFun.contMDiffAt
        (hT.isOpenEmbedding.isOpen_range.mem_nhds hx)
  exact ⟨contMDiff_snd.contMDiffAt.comp x hinv,
    ((contMDiff_coe_sphere (n := 1)).comp contMDiff_fst).contMDiffAt.comp x hinv⟩

end Canon.SeifertDecomposition

end
