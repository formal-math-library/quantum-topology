import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Coherent
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Canon.Other.Proofs.Lemmas.Manifold.PL.LinkSurface
import Canon.Other.Proofs.Lemmas.Manifold.ParametrisationSign

/-!
# Orientations of the tetrahedra of a complex in an orientable 3-manifold

A finite complex mapped continuously and injectively into an orientable 3-manifold has oriented
tetrahedra: an order of the vertices is positive when the affine parametrisation it gives is.
-/

open Set Topology
open Canon.TriangleSurface

namespace Canon.SphereTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine map that takes the origin and the unit points of `ℝ³` to four given points. -/
def tetraMap (a b c d : E) (z : EuclideanSpace ℝ (Fin 3)) : E :=
  a + z 0 • (b - a) + z 1 • (c - a) + z 2 • (d - a)

/-- The open unit simplex of `ℝ³`. -/
def openUnitSimplex : Set (EuclideanSpace ℝ (Fin 3)) :=
  {z | 0 < z 0 ∧ 0 < z 1 ∧ 0 < z 2 ∧ z 0 + z 1 + z 2 < 1}

/-- The centre of the unit simplex. -/
noncomputable def simplexCentre : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / 4, 1 / 4, 1 / 4]

/-- The centre lies in the open simplex. -/
theorem simplexCentre_mem : simplexCentre ∈ openUnitSimplex := by
  simp [simplexCentre, openUnitSimplex]
  norm_num

/-- The open simplex is open. -/
theorem isOpen_openUnitSimplex : IsOpen openUnitSimplex := by
  simp only [openUnitSimplex, ofPred_and]
  refine (isOpen_lt continuous_const (by fun_prop)).inter ((isOpen_lt continuous_const
    (by fun_prop)).inter ((isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)))

variable [DecidableEq E] {a b c d : E}

/-- The affine parametrisation of four affinely independent points is injective, and it takes the
open simplex to the open face. -/
theorem tetraMap_spec (hq : AffineIndependent ℝ ((↑) : ({a, b, c, d} : Finset E) → E))
    (hcard : ({a, b, c, d} : Finset E).card = 4) :
    Function.Injective (tetraMap a b c d) ∧
      ∀ z ∈ openUnitSimplex, tetraMap a b c d z ∈ openFace {a, b, c, d} := by
  have hd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    have key : ∀ x y z : E, ({a, b, c, d} : Finset E) ⊆ {x, y, z} → False := fun x y z h ↦ by
      have := (Finset.card_le_card h).trans Finset.card_le_three
      omega
    refine ⟨fun e ↦ key b c d ?_, fun e ↦ key b c d ?_, fun e ↦ key b c d ?_, fun e ↦ key a c d ?_,
      fun e ↦ key a c d ?_, fun e ↦ key a b d ?_⟩ <;>
      simp [e]
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hd
  let w : EuclideanSpace ℝ (Fin 3) → E → ℝ := fun z v ↦
    if v = a then 1 - (z 0 + z 1 + z 2) else if v = b then z 0 else if v = c then z 1 else z 2
  have hsum : ∀ z, ∑ v ∈ ({a, b, c, d} : Finset E), w z v = 1 := fun z ↦ by
    simp [w, Finset.sum_insert, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm,
      hbc.symm, hbd.symm, hcd.symm]
    ring
  have hcomb : ∀ z, ∑ v ∈ ({a, b, c, d} : Finset E), w z v • v = tetraMap a b c d z := fun z ↦ by
    simp [w, tetraMap, Finset.sum_insert, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm,
      had.symm, hbc.symm, hbd.symm, hcd.symm]
    module
  refine ⟨fun z z' h ↦ ?_, fun z ⟨h0, h1, h2, h3⟩ ↦ ⟨w z, fun v hv ↦ ?_, hsum z, hcomb z⟩⟩
  · have hw := weights_unique hq (w := w z) (w' := w z') (by rw [hsum, hsum])
      (by rw [hcomb, hcomb, h])
    ext i
    fin_cases i
    · simpa [w, hab.symm] using hw b (by simp)
    · simpa [w, hac.symm, hbc.symm] using hw c (by simp)
    · simpa [w, had.symm, hbd.symm, hcd.symm] using hw d (by simp)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [w]
    split_ifs <;> linarith

/-- A complex mapped continuously and injectively into an orientable 3-manifold has oriented
tetrahedra. -/
theorem exists_tetrahedralOrientation {M : Type*} [TopologicalSpace M]
    (hM : IsOrientableManifold 3 M) {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {ρ : E → M} (hρ : ContinuousOn ρ K.space) (hinj : InjOn ρ K.space) :
    ∃ P, IsTetrahedralOrientation (topFaces hK 3) P := by
  classical
  obtain ⟨Pos, hcongr, hconst, haffine⟩ := exists_parametrisationSign hM
  -- an affine change of parameters of negative determinant exchanges the sign
  have hchange : ∀ {φ : EuclideanSpace ℝ (Fin 3) → M} {U}, IsOpen U → ContinuousOn φ U →
      InjOn φ U → ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)),
        A.det = -1 → ∀ z, Matrix.toEuclideanLin A z + t ∈ U →
        (Pos (fun v ↦ φ (Matrix.toEuclideanLin A v + t)) z ↔
          ¬ Pos φ (Matrix.toEuclideanLin A z + t)) := by
    intro φ U hU hφ hi A t hA z hz
    have hdet : LinearMap.det (Matrix.toEuclideanLin A) = -1 := by
      rw [← hA, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    let L := (LinearMap.equivOfDetNeZero (Matrix.toEuclideanLin A)
      (by rw [hdet]; norm_num)).toContinuousLinearEquiv
    have hL : ∀ v, L v = Matrix.toEuclideanLin A v := fun v ↦ rfl
    have h := haffine hU hφ hi L t z (by rwa [hL])
    have hneg : ¬ 0 < (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det := by
      show ¬ 0 < LinearMap.det (Matrix.toEuclideanLin A)
      rw [hdet]
      norm_num
    simp only [hneg, false_iff, hL] at h
    exact h
  have hQ : ∀ {q}, q ∈ topFaces hK 3 → q ∈ K.faces ∧ q.card = 4 := fun h ↦ (mem_topFaces hK).1 h
  have hspec : ∀ {a b c d}, ({a, b, c, d} : Finset E) ∈ topFaces hK 3 →
      ContinuousOn (ρ ∘ tetraMap a b c d) openUnitSimplex ∧
        InjOn (ρ ∘ tetraMap a b c d) openUnitSimplex := by
    intro a b c d h
    obtain ⟨hinjπ, hmem⟩ := tetraMap_spec (K.indep (hQ h).1) (hQ h).2
    have hmaps : MapsTo (tetraMap a b c d) openUnitSimplex K.space := fun z hz ↦
      openFace_subset_space (hQ h).1 (hmem z hz)
    exact ⟨hρ.comp (by unfold tetraMap; fun_prop) hmaps,
      hinj.comp hinjπ.injOn hmaps⟩
  -- a transposition of the vertices fixes the centre
  have hswap : ∀ {a b c d a' b' c' d'}, ({a, b, c, d} : Finset E) ∈ topFaces hK 3 →
      ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)), A.det = -1 →
      Matrix.toEuclideanLin A simplexCentre + t = simplexCentre →
      (∀ v, tetraMap a' b' c' d' v = tetraMap a b c d (Matrix.toEuclideanLin A v + t)) →
      (Pos (ρ ∘ tetraMap a' b' c' d') simplexCentre ↔
        ¬ Pos (ρ ∘ tetraMap a b c d) simplexCentre) := by
    intro a b c d a' b' c' d' h A t hA hfix hcomp
    have h' := hchange isOpen_openUnitSimplex (hspec h).1 (hspec h).2 A t hA simplexCentre
      (hfix.symm ▸ simplexCentre_mem)
    rw [hfix] at h'
    rw [← h']
    exact hcongr (.of_eq (funext fun v ↦ congrArg ρ (hcomp v)))
  refine ⟨fun a b c d ↦ Pos (ρ ∘ tetraMap a b c d) simplexCentre, fun a b c d h ↦ ?_,
    fun a b c d h ↦ ?_, fun a b c d h ↦ ?_, fun a b c d d' h h' hne ↦ ?_⟩
  · refine hswap h !![-1, -1, -1; 0, 1, 0; 0, 0, 1] (WithLp.toLp 2 ![1, 0, 0])
      (by simp [Matrix.det_fin_three]) ?_ fun v ↦ ?_
    · ext i
      fin_cases i <;>
        simp [simplexCentre, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]
      norm_num
    · simp [tetraMap, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]
      module
  · refine hswap h !![0, 1, 0; 1, 0, 0; 0, 0, 1] 0 (by simp [Matrix.det_fin_three]) ?_
      fun v ↦ ?_
    · ext i
      fin_cases i <;>
        simp [simplexCentre, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]
    · simp [tetraMap, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]
      module
  · refine hswap h !![1, 0, 0; 0, 0, 1; 0, 1, 0] 0 (by simp [Matrix.det_fin_three]) ?_
      fun v ↦ ?_
    · ext i
      fin_cases i <;>
        simp [simplexCentre, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]
    · simp [tetraMap, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]
      module
  -- the two tetrahedra folded along their common triangle
  let fold : EuclideanSpace ℝ (Fin 3) → E := fun z ↦
    if 0 ≤ z 2 then tetraMap a b c d z else tetraMap a b c d' (WithLp.toLp 2 ![z 0, z 1, -z 2])
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {z | 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 + |z 2| < 1}
  obtain ⟨hi, hmem⟩ := tetraMap_spec (K.indep (hQ h).1) (hQ h).2
  obtain ⟨hi', hmem'⟩ := tetraMap_spec (K.indep (hQ h').1) (hQ h').2
  set q := ({a, b, c, d} : Finset E) with hq
  set q' := ({a, b, c, d'} : Finset E) with hq'
  have hne' : ({a, b, c} : Finset E) ≠ q ∧ ({a, b, c} : Finset E) ≠ q' ∧ q ≠ q' := by
    have h3 := (Finset.card_le_three (a := a) (b := b) (c := c))
    refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
    · have := (hQ h).2
      rw [← e] at this
      omega
    · have := (hQ h').2
      rw [← e] at this
      omega
    · have hd : d ∈ q' := e ▸ (by simp [hq])
      have hdn : d ∉ ({a, b, c} : Finset E) := fun hd' ↦ by
        have h4 := (hQ h).2
        have : q = {a, b, c} := by
          rw [hq]
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd' ⊢
          constructor
          · rintro (h | h | h | rfl) <;> tauto
          · tauto
        rw [this] at h4
        omega
      simp only [hq', Finset.mem_insert, Finset.mem_singleton] at hd hdn
      tauto
  have hmid : ∀ z ∈ U, z 2 = 0 → tetraMap a b c d z ∈ openFace ({a, b, c} : Finset E) := by
    rintro z ⟨h0, h1, h2⟩ hz
    rw [hz, abs_zero, add_zero] at h2
    have hab : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      have key : ∀ x y w : E, q ⊆ {x, y, w} → False := fun x y w hs ↦ by
        have := (Finset.card_le_card hs).trans Finset.card_le_three
        have := (hQ h).2
        omega
      refine ⟨fun e ↦ key b c d ?_, fun e ↦ key b c d ?_, fun e ↦ key a c d ?_⟩ <;>
        simp [hq, e]
    refine ⟨fun v ↦ if v = a then 1 - (z 0 + z 1) else if v = b then z 0 else z 1, fun v hv ↦ ?_,
      ?_, ?_⟩
    · simp only
      split_ifs <;> linarith
    · simp [Finset.sum_insert, hab.1, hab.1.symm, hab.2.1, hab.2.1.symm, hab.2.2, hab.2.2.symm]
    · simp [tetraMap, hz, Finset.sum_insert, hab.1, hab.1.symm, hab.2.1, hab.2.1.symm, hab.2.2,
        hab.2.2.symm]
      module
  have habc : ({a, b, c} : Finset E) ∈ K.faces :=
    K.down_closed (hQ h).1 (by simp [hq, Finset.insert_subset_iff]) (by simp)
  have hplace : ∀ z ∈ U, ∃ s ∈ K.faces, fold z ∈ openFace s ∧
      (0 < z 2 → s = q) ∧ (z 2 = 0 → s = {a, b, c}) ∧ (z 2 < 0 → s = q') := by
    rintro z ⟨h0, h1, h2⟩
    rcases lt_trichotomy (z 2) 0 with hz | hz | hz
    · refine ⟨q', (hQ h').1, ?_, fun g ↦ absurd g (by linarith), fun g ↦ absurd g hz.ne,
        fun _ ↦ rfl⟩
      simp only [fold, if_neg hz.not_ge]
      refine hmem' _ ⟨?_, ?_, ?_, ?_⟩ <;> simp [h0, h1, hz]
      rw [abs_of_neg hz] at h2
      linarith
    · refine ⟨_, habc, ?_, fun g ↦ absurd g (by linarith), fun _ ↦ rfl,
        fun g ↦ absurd g (by linarith)⟩
      simp only [fold, if_pos hz.ge]
      exact hmid z ⟨h0, h1, h2⟩ hz
    · refine ⟨q, (hQ h).1, ?_, fun _ ↦ rfl, fun g ↦ absurd g hz.ne',
        fun g ↦ absurd g (by linarith)⟩
      simp only [fold, if_pos hz.le]
      rw [abs_of_pos hz] at h2
      exact hmem _ ⟨h0, h1, hz, h2⟩
  have hUo : IsOpen U := by
    simp only [U, ofPred_and]
    exact (isOpen_lt continuous_const (by fun_prop)).inter
      ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const))
  have hUc : IsPreconnected U := by
    refine Convex.isPreconnected ?_
    rintro x ⟨x0, x1, x2⟩ y ⟨y0, y1, y2⟩ r s hr hs hrs
    have habs : |r * x 2 + s * y 2| ≤ r * |x 2| + s * |y 2| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hs]
    rcases hr.eq_or_lt with rfl | hr'
    · obtain rfl : s = 1 := by linarith
      simpa [U] using And.intro y0 ⟨y1, y2⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · exact add_pos_of_pos_of_nonneg (mul_pos hr' x0) (mul_nonneg hs y0.le)
    · exact add_pos_of_pos_of_nonneg (mul_pos hr' x1) (mul_nonneg hs y1.le)
    · nlinarith [mul_lt_mul_of_pos_left x2 hr', mul_le_mul_of_nonneg_left y2.le hs]
  have hfc : ContinuousOn (ρ ∘ fold) U := by
    refine hρ.comp (Continuous.continuousOn ?_) fun z hz ↦ ?_
    · refine Continuous.if_le (by unfold tetraMap; fun_prop) (by unfold tetraMap; fun_prop)
        continuous_const (by fun_prop) fun z hz ↦ ?_
      simp [tetraMap, ← hz]
    · obtain ⟨s, hs, hzs, -⟩ := hplace z hz
      exact openFace_subset_space hs hzs
  have hfi : InjOn (ρ ∘ fold) U := by
    intro x hx y hy e
    obtain ⟨s, hs, hxs, sx⟩ := hplace x hx
    obtain ⟨s', hs', hys, sy⟩ := hplace y hy
    have e' : fold x = fold y :=
      hinj (openFace_subset_space hs hxs) (openFace_subset_space hs' hys) e
    obtain rfl := face_eq_of_mem_openFace hs hs' hxs (e' ▸ hys)
    have hsgn : 0 ≤ x 2 ↔ 0 ≤ y 2 := by
      rcases lt_trichotomy (x 2) 0 with g | g | g <;> rcases lt_trichotomy (y 2) 0 with g' | g' | g'
      all_goals first
        | exact iff_of_true (by linarith) (by linarith)
        | exact iff_of_false (by linarith) (by linarith)
        | (exfalso; simp only [g, g', forall_true_left] at sx sy; grind)
    simp only [fold] at e'
    by_cases g : 0 ≤ x 2
    · rw [if_pos g, if_pos (hsgn.1 g)] at e'
      exact hi e'
    · rw [if_neg g, if_neg fun g' ↦ g (hsgn.2 g')] at e'
      have := hi' e'
      ext i
      fin_cases i
      · simpa using congrArg (· 0) this
      · simpa using congrArg (· 1) this
      · simpa using congrArg (· 2) this
  -- the sign is the same on both sides of the fold
  set z' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 1 / 4, -(1 / 4)] with hz'
  have hzU : simplexCentre ∈ U := by simp [U, simplexCentre]; norm_num
  have hzU' : z' ∈ U := by simp [U, hz']; norm_num
  have h1 : Pos (ρ ∘ fold) simplexCentre ↔ Pos (ρ ∘ tetraMap a b c d) simplexCentre := by
    refine hcongr ?_
    filter_upwards [isOpen_openUnitSimplex.mem_nhds simplexCentre_mem] with z hz
    simp [fold, hz.2.2.1.le]
  let R : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, -1]
  have hR : ∀ v, Matrix.toEuclideanLin R v + 0 = WithLp.toLp 2 ![v 0, v 1, -v 2] := fun v ↦ by
    ext i
    fin_cases i <;> simp [R, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]
  have hRz : Matrix.toEuclideanLin R z' + 0 = simplexCentre := by
    rw [hR, hz', simplexCentre]
    ext i
    fin_cases i <;> simp
  have h2 : Pos (ρ ∘ fold) z' ↔ ¬ Pos (ρ ∘ tetraMap a b c d') simplexCentre := by
    have h2' := hchange isOpen_openUnitSimplex (hspec h').1 (hspec h').2 R 0
      (by simp [R, Matrix.det_fin_three]) z' (hRz.symm ▸ simplexCentre_mem)
    rw [hRz] at h2'
    rw [← h2']
    refine hcongr ?_
    filter_upwards [(isOpen_lt (by fun_prop) continuous_const :
      IsOpen {z : EuclideanSpace ℝ (Fin 3) | z 2 < 0}).mem_nhds
        (by simp [hz'] : z' 2 < 0)] with z hz
    simp only [Function.comp_apply, fold, if_neg (not_le.2 hz), hR]
  rw [← h1, hconst hUo hUc hfc hfi _ hzU _ hzU', h2]

end Canon.SphereTheorem
