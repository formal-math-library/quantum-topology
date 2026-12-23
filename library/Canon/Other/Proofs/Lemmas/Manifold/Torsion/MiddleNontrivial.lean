import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ScaledTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMeridianLinking
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.OffWeight
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExponentChar
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExteriorFlags
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonGenerators

/-!
# Values of the cycles of a collar as sums round dual cycles

A homomorphism on the one-chains of a collar that vanishes on boundaries takes on cycles values
in the group of the sums of the weights of stars round the dual cycles. When on the straight edges
in a simplex it is an additive function of two points, these are the sums of this function between
points of the triangles and tetrahedra. So a character that is not one on a loop of a collar in
the complement of a link is not one on the sum round some dual cycle.

## Main results

* `Canon.SmoothTriangulation.IsFlagSubdivision.hom_mem_closure_dualCycles`
* `Canon.SmoothTriangulation.IsFlagSubdivision.hom_mem_closure_valueSums`
* `Canon.SmoothTriangulation.IsFlagSubdivision.exists_dualCycle_exponentChar_ne_one`
* `Canon.SmoothTriangulation.IsFlagSubdivision.exists_dualCycle_exponentChar_ne_one_of_tube`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff unitInterval
open Canon.SolidTorus (coverManifoldOrientation)

namespace Canon.SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [Nonempty M] {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C C₀ : Finset (Fin T.numVertices)}
  {A : Type} [AddCommGroup A]

/-- The change of a function of two middle faces round a list of tetrahedra. -/
def cycleSum {V : Type} [DecidableEq V] (w : Finset V → Finset V → A) (k : ℕ)
    (τ : ℕ → Finset V) : A :=
  ∑ i ∈ Finset.range k,
    (w (τ (i + 1) ∩ τ (i + 1 + 1)) (τ (i + 1)) -
      w (τ (i + 1) ∩ τ (i + 1 + 1)) (τ (i + 1 + 1)))

omit [Nonempty M] in
/-- A homomorphism on a collar takes on cycles sums of weights of stars round dual cycles. -/
theorem IsFlagSubdivision.hom_mem_closure_dualCycles (h : T.IsFlagSubdivision T' F)
    (hor : IsOrientableManifold 3 M) (hb : manifoldBoundary 3 M = ∅)
    (hC : ∀ s ∈ T.complex.faces, s ⊆ C → s.card ≤ 2)
    {vtx : Finset (Fin T.numVertices) → Fin T'.numVertices}
    (hvtx : ∀ s ∈ T.complex.faces, F (vtx s) = s) {a b lam : ℝ} (ha : 0 ≤ a) (hb' : b ≤ 1)
    (hlam : lam ∈ Ioo a b) {Φ : singularChains (Fin T'.numVertices → ℝ) 1 →+ A}
    (hΦ : ∀ d ∈ chainsWithin (collarCoords F C a b) 2, Φ (singularBoundary _ 1 d) = 0)
    {c : singularChains (Fin T'.numVertices → ℝ) 1}
    (hc : c ∈ chainsWithin (collarCoords F C a b) 1) (hc0 : singularBoundary _ 0 c = 0) :
    Φ c ∈ AddSubgroup.closure {x | ∃ k τ, IsDualCycle T.complex.faces C k τ ∧
      x = cycleSum (fun g g' => starWeight F C vtx lam Φ (vtx g) (vtx g')) k τ} := by
  classical
  obtain ⟨o, ho, hconn⟩ := T.exists_isCoreComplex hor hb hC
  set H := AddSubgroup.closure {x | ∃ k τ, IsDualCycle T.complex.faces C k τ ∧
    x = cycleSum (fun g g' => starWeight F C vtx lam Φ (vtx g) (vtx g')) k τ}
  let q := QuotientAddGroup.mk' H
  let w : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → A ⧸ H :=
    fun g g' => starWeight F C vtx lam (q.comp Φ) (vtx g) (vtx g')
  have hq : ∀ g g', w g g' = q (starWeight F C vtx lam Φ (vtx g) (vtx g')) := fun g g' => by
    simp [w, starWeight]
  have hΦ' : ∀ d ∈ chainsWithin (collarCoords F C a b) 2,
      (q.comp Φ) (singularBoundary _ 1 d) = 0 := fun d hd => by simp [hΦ d hd]
  obtain ⟨φ, hφ⟩ := ho.exists_potential_of_dualCycles hconn w
    (fun x y u hx hy hu hxy hyu => h.starWeight_add hvtx hb' hlam ha hΦ'
      (by rw [hvtx x hx.mem]; exact hx.not_subset) (by rw [hvtx x hx.mem]; exact hx.inter_nonempty)
      (by rwa [hvtx x hx.mem, hvtx y hy]) (by rwa [hvtx y hy, hvtx u hu]))
    fun k τ hτ => by
      refine Eq.trans ?_ ((QuotientAddGroup.eq_zero_iff _).2
        (AddSubgroup.subset_closure ⟨k, τ, hτ, rfl⟩ :
          cycleSum (fun g g' => starWeight F C vtx lam Φ (vtx g) (vtx g')) k τ ∈ H))
      simp only [hq]
      show _ = q _
      simp [cycleSum, map_sum, map_sub]
  refine (QuotientAddGroup.eq_zero_iff _).1 (h.hom_eq_zero_of_starWeight hvtx hb' hlam ha hΦ'
    (fun v => φ (F v)) (fun v u hv hne hvu => ?_) hc hc0)
  have e := hφ (F v) (F u) ⟨h.face_mem v, hv, hne⟩ (h.face_mem u) hvu
  have hvv : vtx (F v) = v := h.injective (hvtx _ (h.face_mem v))
  have huu : vtx (F u) = u := h.injective (hvtx _ (h.face_mem u))
  simp only [w, hvv, huu] at e
  exact e

open Classical in
/-- When on straight edges in a simplex a homomorphism is an additive function of two points, it
takes on the cycles of a collar sums of that function between points of the faces round dual
cycles. -/
theorem IsFlagSubdivision.hom_mem_closure_valueSums (h : T.IsFlagSubdivision T' F)
    (hor : IsOrientableManifold 3 M) (hb : manifoldBoundary 3 M = ∅)
    (hC : ∀ s ∈ T.complex.faces, s ⊆ C → s.card ≤ 2) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb' : b ≤ 1) {S : Set M}
    (hS : ∀ (y : Fin T'.numVertices → ℝ) (hy : y ∈ collarCoords F C a b),
      T'.homeo ⟨y, hy.1⟩ ∈ S)
    (W : ↥S → ↥S → A)
    (hadd : ∀ s ∈ T.complex.faces, ∀ x y z : ↥S, (x : M) ∈ T.simplex s → (y : M) ∈ T.simplex s →
      (z : M) ∈ T.simplex s → W x y + W y z = W x z)
    (pt : Finset (Fin T.numVertices) → ↥S)
    (hpt : ∀ g, IsMiddleFace T.complex.faces C g → (pt g : M) ∈ T.simplex g)
    {Φ : singularChains (Fin T'.numVertices → ℝ) 1 →+ A}
    (hΦ : ∀ d ∈ chainsWithin (collarCoords F C a b) 2, Φ (singularBoundary _ 1 d) = 0)
    (hΦW : ∀ t ∈ T'.complex.faces, ∀ x y, ∀ (hx : x ∈ collarCoords F C a b)
      (hy : y ∈ collarCoords F C a b), x ∈ closedSimplex t → y ∈ closedSimplex t →
        Φ (straightEdgeChain x y) = W ⟨_, hS x hx⟩ ⟨_, hS y hy⟩)
    {c : singularChains (Fin T'.numVertices → ℝ) 1}
    (hc : c ∈ chainsWithin (collarCoords F C a b) 1) (hc0 : singularBoundary _ 0 c = 0) :
    Φ c ∈ AddSubgroup.closure {x | ∃ k τ, IsDualCycle T.complex.faces C k τ ∧
      x = cycleSum (fun g g' => W (pt g) (pt g')) k τ} := by
  classical
  have : Nonempty (Fin T'.numVertices) := by
    obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 (T'.homeo.symm (Classical.arbitrary M)).2
    obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.1.2.trans_ne one_ne_zero)
    exact ⟨v⟩
  let vtx : Finset (Fin T.numVertices) → Fin T'.numVertices := invFun F
  have hvtx : ∀ s ∈ T.complex.faces, F (vtx s) = s := fun s hs => invFun_eq (h.exists_vertex hs)
  set lam := (a + b) / 2
  have hlam : lam ∈ Ioo a b := ⟨by simp only [lam]; linarith, by simp only [lam]; linarith⟩
  have h01 : lam ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hlam.1.le, hlam.2.le.trans hb'⟩
  refine AddSubgroup.closure_le _ |>.2 ?_ (h.hom_mem_closure_dualCycles hor hb hC hvtx ha hb' hlam
    hΦ hc hc0)
  rintro _ ⟨k, τ, hτ, rfl⟩
  -- a point of the collar over every middle face
  have hcore : ∀ g, IsMiddleFace T.complex.faces C g →
      F (vtx (g ∩ C)) = g ∩ C ∧ F (vtx g) = g := fun g hg =>
    ⟨hvtx _ ((T.complex.isRelLowerSet_faces hg.mem).2 Finset.inter_subset_left hg.inter_nonempty),
      hvtx g hg.mem⟩
  let y : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Fin T'.numVertices → ℝ :=
    fun g g' => (1 - lam) • Pi.single (vtx (g ∩ C)) 1 + lam • Pi.single (vtx g') 1
  have hmem : ∀ {g g'}, IsMiddleFace T.complex.faces C g → g' ∈ T.complex.faces → g ⊆ g' →
      ∀ {t}, t ∈ T'.complex.faces → vtx (g ∩ C) ∈ t → vtx g' ∈ t →
        y g g' ∈ collarCoords F C a b ∧ y g g' ∈ closedSimplex t :=
    fun {g g'} hg hg' hgg t ht h₁ h₂ => by
    have := mixture_mem_piece (F := F) (C := C) (a := a) (b := b) hlam h₁ h₂
      (by rw [(hcore g hg).1]; exact Finset.inter_subset_right)
      (by rw [hvtx g' hg']; exact fun e => hg.not_subset (hgg.trans e)) h01
    exact ⟨collarPiece_subset ht this, this.1⟩
  have hpair : ∀ {g g'}, IsMiddleFace T.complex.faces C g → g' ∈ T.complex.faces → g ⊆ g' →
      ({vtx (g ∩ C), vtx g'} : Finset _) ∈ T'.complex.faces := fun {g g'} hg hg' hgg =>
    h.face_of_chain (Finset.insert_nonempty _ _) fun u hu v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      have e : F (vtx (g ∩ C)) ⊆ F (vtx g') := by
        rw [(hcore g hg).1, hvtx g' hg']; exact Finset.inter_subset_left.trans hgg
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      exacts [.inl subset_rfl, .inl e, .inr e, .inl subset_rfl]
  have hY : ∀ {g g'}, IsMiddleFace T.complex.faces C g → g' ∈ T.complex.faces → g ⊆ g' →
      y g g' ∈ collarCoords F C a b := fun hg hg' hgg =>
    (hmem hg hg' hgg (hpair hg hg' hgg) (by simp) (by simp)).1
  have hsimp : ∀ {g g'} (hg : IsMiddleFace T.complex.faces C g) (hg' : g' ∈ T.complex.faces)
      (hgg : g ⊆ g'), T'.homeo ⟨y g g', (hY hg hg' hgg).1⟩ ∈ T.simplex g' :=
    fun {g g'} hg hg' hgg => by
    refine (Triangulation.mem_simplex_iff_weights _).2 ?_
    have hw : T'.weights (T'.homeo ⟨y g g', (hY hg hg' hgg).1⟩) = y g g' := by
      simp [Triangulation.weights]
    refine ⟨T.weights_mem_stdSimplex _, fun i hi => ?_⟩
    rw [h.weights_eq, Finset.sum_apply, hw]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : i ∈ F v
    · have h₁ : v ≠ vtx (g ∩ C) := fun e => hi (hgg (Finset.inter_subset_left
        (by rw [← (hcore g hg).1, ← e]; exact hv)))
      have h₂ : v ≠ vtx g' := fun e => hi (by rw [← hvtx g' hg', ← e]; exact hv)
      simp [y, h₁, h₂]
    · simp [simplexBarycentre, hv]
  let z : Finset (Fin T.numVertices) → ↥S := fun g =>
    if hg : IsMiddleFace T.complex.faces C g then ⟨_, hS _ (hY hg hg.mem subset_rfl)⟩ else pt g
  have hz : ∀ g, IsMiddleFace T.complex.faces C g → (z g : M) ∈ T.simplex g := fun g hg => by
    simp only [z, dif_pos hg]
    exact hsimp hg hg.mem subset_rfl
  have hsub : ∀ {g g' : Finset (Fin T.numVertices)}, g' ∈ T.complex.faces → g ⊆ g' →
      ∀ {x : M}, x ∈ T.simplex g → x ∈ T.simplex g' := fun {g g'} _ hgg {x} hx =>
    (Triangulation.mem_simplex_iff_weights _).2
    (closedSimplex_mono hgg ((Triangulation.mem_simplex_iff_weights _).1 hx))
  -- the weight of stars is the change between these points
  have hstar : ∀ {g g'}, IsMiddleFace T.complex.faces C g → g' ∈ T.complex.faces → g ⊆ g' →
      starWeight F C vtx lam Φ (vtx g) (vtx g') = W (z g) (z g') := fun {g g'} hg hg' hgg => by
    have hm' := hg.of_subset hg' hgg
    have hA : ({vtx (g ∩ C), vtx g, vtx g'} : Finset _) ∈ T'.complex.faces :=
      h.face_of_chain (Finset.insert_nonempty _ _) fun u hu v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        have e₁ : F (vtx (g ∩ C)) ⊆ F (vtx g) := by
          rw [(hcore g hg).1, (hcore g hg).2]; exact Finset.inter_subset_left
        have e₂ : F (vtx g) ⊆ F (vtx g') := by rwa [(hcore g hg).2, hvtx g' hg']
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        exacts [.inl subset_rfl, .inl e₁, .inl (e₁.trans e₂), .inr e₁, .inl subset_rfl, .inl e₂,
          .inr (e₁.trans e₂), .inr e₂, .inl subset_rfl]
    have hB : ({vtx (g ∩ C), vtx (g' ∩ C), vtx g'} : Finset _) ∈ T'.complex.faces :=
      h.face_of_chain (Finset.insert_nonempty _ _) fun u hu v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        have e₁ : F (vtx (g ∩ C)) ⊆ F (vtx (g' ∩ C)) := by
          rw [(hcore g hg).1, (hcore g' hm').1]; exact Finset.inter_subset_inter_right hgg
        have e₂ : F (vtx (g' ∩ C)) ⊆ F (vtx g') := by
          rw [(hcore g' hm').1, hvtx g' hg']; exact Finset.inter_subset_left
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        exacts [.inl subset_rfl, .inl e₁, .inl (e₁.trans e₂), .inr e₁, .inl subset_rfl, .inl e₂,
          .inr (e₁.trans e₂), .inr e₂, .inl subset_rfl]
    have a₁ := hmem hg hg.mem subset_rfl hA (by simp) (by simp)
    have a₂ := hmem hg hg' hgg hA (by simp) (by simp)
    have b₁ := hmem hm' hg' subset_rfl hB (by simp) (by simp)
    have b₂ := hmem hg hg' hgg hB (by simp) (by simp)
    have e₁ : starCentre F C vtx lam (vtx g) = y g g := by rw [starCentre, (hcore g hg).2]
    have e₂ : starCentre F C vtx lam (vtx g') = y g' g' := by rw [starCentre, hvtx g' hg']
    have e₃ : (1 - lam) • Pi.single (vtx (F (vtx g) ∩ C)) 1 + lam • Pi.single (vtx g') 1 =
        y g g' := by rw [(hcore g hg).2]
    rw [starWeight, e₁, e₂, e₃, hΦW _ hA _ _ a₁.1 a₂.1 a₁.2 a₂.2,
      hΦW _ hB _ _ b₁.1 b₂.1 b₁.2 b₂.2]
    have h1 : (⟨_, hS _ a₁.1⟩ : ↥S) = z g := by simp only [z, dif_pos hg]
    have h2 : (⟨_, hS _ b₁.1⟩ : ↥S) = z g' := by simp only [z, dif_pos hm']
    rw [h1, h2, sub_eq_iff_eq_add,
      hadd g' hg' _ _ _ (hsub hg' hgg (hz g hg)) (hz g' hm') (hsimp hg hg' hgg)]
  -- moving the points changes nothing round a cycle
  refine AddSubgroup.subset_closure ⟨k, τ, hτ, ?_⟩
  have hmid : ∀ j, IsMiddleFace T.complex.faces C (τ j) ∧
      IsMiddleFace T.complex.faces C (τ j ∩ τ (j + 1)) := fun j => ⟨(hτ.tet j).1, (hτ.wall j).1⟩
  let δ : Finset (Fin T.numVertices) → A := fun g => W (pt g) (z g)
  have key : ∀ {g g'}, IsMiddleFace T.complex.faces C g → g' ∈ T.complex.faces → g ⊆ g' →
      starWeight F C vtx lam Φ (vtx g) (vtx g') = W (pt g) (pt g') + δ g' - δ g :=
    fun {g g'} hg hg' hgg => by
      have hm' := hg.of_subset hg' hgg
      have hg₁ := hsub hg' hgg (hpt g hg)
      have hg₂ := hsub hg' hgg (hz g hg)
      rw [hstar hg hg' hgg]
      simp only [δ]
      rw [hadd g' hg' _ _ _ hg₁ (hpt g' hm') (hz g' hm'),
        ← hadd g' hg' _ (z g) _ hg₁ hg₂ (hz g' hm')]
      abel
  have hperiod : δ (τ (k + 1)) = δ (τ 1) := by rw [add_comm k 1, hτ.periodic]
  calc cycleSum (fun g g' => starWeight F C vtx lam Φ (vtx g) (vtx g')) k τ
      = cycleSum (fun g g' => W (pt g) (pt g')) k τ +
          ∑ i ∈ Finset.range k, (δ (τ (i + 1)) - δ (τ (i + 1 + 1))) := by
        rw [cycleSum, cycleSum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [key (hmid (i + 1)).2 (hmid (i + 1)).1.mem Finset.inter_subset_left,
          key (hmid (i + 1)).2 (hmid (i + 1 + 1)).1.mem Finset.inter_subset_right]
        abel
    _ = _ := by
      rw [Finset.sum_range_sub' (fun i => δ (τ (i + 1))) k, hperiod, sub_self, add_zero]

open Classical in
/-- A character that is not one on a loop in a collar of a component of the subcomplex in the
complement of a link is not one on the sum of the linking values round some dual cycle at it. -/
theorem IsFlagSubdivision.exists_dualCycle_exponentChar_ne_one [T2Space M]
    (h : T.IsFlagSubdivision T' F)
    (hor : IsOrientableManifold 3 M) (hb : manifoldBoundary 3 M = ∅)
    (hC : ∀ s ∈ T.complex.faces, s ⊆ C → s.card ≤ 2) (hC₀ : C₀ ⊆ C)
    (hclosed : ∀ s ∈ T.complex.faces, s ⊆ C → (s ∩ C₀).Nonempty → s ⊆ C₀)
    {L : Link} (e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ)
    {W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    {θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
      (∀ t, (γ t : M) ∈ T.simplex s) → ∀ i, W x y i =
        -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) + θ y i - θ x i)
    (pt : Finset (Fin T.numVertices) → ↥(T.simplex C)ᶜ)
    (hpt : ∀ g, IsMiddleFace T.complex.faces C g → (pt g : M) ∈ T.simplex g)
    {x : ↥(L.sphereImage)ᶜ} (p : Path x x)
    (hp : ∀ t, T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C₀) (e (p t)) ∈ Ioo (0 : ℝ) 1)
    {u : Fin L.numComponents → ℂ}
    (hu : exponentChar u (fun i => L.linkingCocycle i (Hurewicz.pathSimplex p)) ≠ 1) :
    ∃ k τ, IsDualCycle T.complex.faces C k τ ∧ (∀ i, τ i ∩ C ⊆ C₀) ∧
      exponentChar u (cycleSum (fun g g' => W (pt g) (pt g')) k τ) ≠ 1 := by
  classical
  have : Nonempty (Fin T'.numVertices) := by
    obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 (T'.homeo.symm (Classical.arbitrary M)).2
    obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.1.2.trans_ne one_ne_zero)
    exact ⟨v⟩
  let vtx : Finset (Fin T.numVertices) → Fin T'.numVertices := invFun F
  have hvtx : ∀ s ∈ T.complex.faces, F (vtx s) = s := fun s hs => invFun_eq (h.exists_vertex hs)
  have hmid : ∀ {g}, IsMiddleFace T.complex.faces C₀ g → IsMiddleFace T.complex.faces C g :=
    fun {g} hg => ⟨hg.mem, fun hgC => hg.not_subset (hclosed g hg.mem hgC hg.inter_nonempty),
      hg.inter_nonempty.mono (Finset.inter_subset_inter_left hC₀)⟩
  set Y := collarCoords F C₀ 0 1
  have hS : ∀ (y : Fin T'.numVertices → ℝ) (hy : y ∈ Y),
      T'.homeo ⟨y, hy.1⟩ ∈ (T.simplex C)ᶜ := fun y hy hyC => by
    obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy.2.1.ne'
    have hvC₀ := (Finset.mem_filter.1 hv).2
    obtain ⟨t, -, hyt, -, -, hmeet, -, -⟩ := h.exists_below hvtx le_rfl hy hvC₀ hne
    obtain ⟨i, hi, hiC⟩ := Finset.not_subset.1 fun hvC =>
      hvC₀ (hclosed (F v) (h.face_mem v) hvC hmeet)
    have h0 := ((Triangulation.mem_simplex_iff_weights _).1 hyC).2 i hiC
    have hw : T'.weights (T'.homeo ⟨y, hy.1⟩) = y := by simp [Triangulation.weights]
    rw [h.weights_eq, hw, Finset.sum_apply] at h0
    have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => mul_nonneg (hyt.1.1 w)
      (by simp only [simplexBarycentre]; split_ifs <;> positivity)).1 h0 v (Finset.mem_univ v)
    simp [simplexBarycentre, hi, hne, Finset.card_eq_zero, (h.nonempty v).ne_empty] at this
  let f : C(↥Y, ↥(L.sphereImage)ᶜ) :=
    ⟨fun y => e.symm ⟨T'.homeo ⟨y.1, y.2.1⟩, hS y.1 y.2⟩, e.symm.continuous.comp
      ((T'.homeo.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)⟩
  let Θ : singularChains ↥(L.sphereImage)ᶜ 0 →+ (Fin L.numComponents → ℤ) :=
    evalChain fun q => θ (e (q (stdSimplex.vertex 0)))
  let ψ : singularChains ↥(L.sphereImage)ᶜ 1 →+ (Fin L.numComponents → ℤ) :=
    -L.chainAngles + Θ.comp (singularBoundary _ 0)
  let Φ : singularChains (Fin T'.numVertices → ℝ) 1 →+ (Fin L.numComponents → ℤ) :=
    ψ.comp ((pushChain f 1).comp (chainRestriction Y 1))
  have hψ : ∀ (s₁ : SingularSimplex ↥(L.sphereImage)ᶜ 1) i, ψ s₁.toChain i =
      -L.linkingCocycle i s₁ + θ (e (s₁ (stdSimplex.vertex 1))) i -
        θ (e (s₁ (stdSimplex.vertex 0))) i := fun s₁ i => by
    simp only [ψ, Θ, AddMonoidHom.add_apply, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply,
      singularBoundary_toChain, SingularSimplex.face, Pi.add_apply, Pi.neg_apply]
    simp [Link.linkingCocycle]
    ring
  have hΦ : ∀ d ∈ chainsWithin Y 2, Φ (singularBoundary _ 1 d) = 0 := fun d hd => by
    simp only [Φ, AddMonoidHom.comp_apply]
    rw [← pushChain_chainRestriction hd, ← pushChain_singularBoundary,
      chainRestriction_pushChain, pushChain_singularBoundary]
    funext i
    simp [ψ, ← L.evalChain_linkingCocycle, L.evalChain_linkingCocycle_boundary,
      singularBoundary_boundary]
  have hsubY : ∀ s₁ : SingularSimplex (Fin T'.numVertices → ℝ) 1, ∀ hs₁ : range s₁ ⊆ Y,
      Φ s₁.toChain = ψ (SingularSimplex.toChain
        (f.comp ⟨fun t => ⟨s₁ t, hs₁ ⟨t, rfl⟩⟩, s₁.continuous.subtype_mk _⟩)) := fun s₁ hs₁ => by
    simp only [Φ, AddMonoidHom.comp_apply, chainRestriction, evalChain_toChain]
    rw [dif_pos hs₁, pushChain_toChain]
  have hpY : ∀ t : I, (T'.homeo.symm (e (p t))).1 ∈ Y := fun t => ⟨(T'.homeo.symm _).2, hp t⟩
  have hcl := h.hom_mem_closure_valueSums hor hb (fun s hs hs' => hC s hs (hs'.trans hC₀))
    le_rfl zero_lt_one le_rfl (S := (T.simplex C)ᶜ) hS W
    (fun s hs x y z hx hy hz => linkingValues_add hW hs hx hy hz) pt
    (fun g hg => hpt g (hmid hg)) hΦ (fun t ht x y hx hy hxt hyt => ?_)
    (c := (pathSimplex (⟨fun r => (T'.homeo.symm (e (p r))).1, continuous_subtype_val.comp
      (T'.homeo.symm.continuous.comp (continuous_subtype_val.comp
        (e.continuous.comp p.continuous)))⟩ : C(I, Fin T'.numVertices → ℝ))).toChain)
    (toChain_mem_chainsOf (range_subset_iff.2 fun r => hpY _))
    (by rw [singularBoundary_pathSimplex]; simp)
  · by_contra hcon
    push Not at hcon
    refine hu ?_
    let Z : AddSubgroup (Fin L.numComponents → ℤ) :=
      { carrier := {v | exponentChar u v = 1}
        zero_mem' := AddChar.map_zero_eq_one _
        add_mem' := fun {a b} (ha : exponentChar u a = 1) (hb : exponentChar u b = 1) => by
          show exponentChar u (a + b) = 1
          rw [AddChar.map_add_eq_mul, ha, hb, mul_one]
        neg_mem' := fun {a} (ha : exponentChar u a = 1) => by
          show exponentChar u (-a) = 1
          rw [AddChar.map_neg_eq_inv, ha, inv_one] }
    have hker : _ ∈ Z := AddSubgroup.closure_le Z |>.2 (by
      rintro _ ⟨k, τ, hτ, rfl⟩
      exact hcon k τ
        ⟨hτ.three_le, hτ.periodic, fun i => ⟨hmid (hτ.tet i).1, (hτ.tet i).2⟩,
          fun i => ⟨hmid (hτ.wall i).1, (hτ.wall i).2⟩, hτ.injOn⟩ fun i => by
          have hm := (hτ.tet i).1
          obtain ⟨v, hv⟩ := hm.inter_nonempty
          rw [Finset.mem_inter] at hv
          exact hclosed _ ((T.complex.isRelLowerSet_faces hm.mem).2 Finset.inter_subset_left
            (hm.inter_nonempty.mono (Finset.inter_subset_inter_left hC₀)))
            Finset.inter_subset_right ⟨v, by simp [hv.1, hv.2, hC₀ hv.2]⟩) hcl
    rw [hsubY _ (range_subset_iff.2 fun r => hpY _)] at hker
    have hval : ∀ g : C(stdSimplex ℝ (Fin 2), ↥Y),
        (∀ r, (g r).1 = (T'.homeo.symm
          (e (p ⟨r 1, stdSimplex.zero_le r 1, stdSimplex.le_one r 1⟩))).1) →
        ψ (SingularSimplex.toChain (f.comp g)) =
          -fun i => L.linkingCocycle i (Hurewicz.pathSimplex p) := fun g hg => funext fun i => by
      rw [show f.comp g = Hurewicz.pathSimplex p from ContinuousMap.ext fun r => by
        simp [f, Hurewicz.pathSimplex, hg]
        rfl, hψ]
      simp [Hurewicz.pathSimplex]
    rw [hval _ fun r => rfl] at hker
    exact inv_eq_one.1 ((AddChar.map_neg_eq_inv _ _).symm.trans hker)
  · -- straight edges
    obtain ⟨s, hs, hts⟩ : ∃ s ∈ T.complex.faces, ∀ v ∈ t, F v ⊆ s := by
      obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image t (fun v => (F v).card)
        (T'.complex.isRelLowerSet_faces ht).1
      exact ⟨F v, h.face_mem v, fun w hw => (h.chain t ht w hw v hv).elim id fun hvw =>
        (Finset.eq_of_subset_of_card_le hvw (hmax w hw)).symm.subset⟩
    have hseg : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • x + r • y ∈ Y := fun r hr =>
      collarPiece_subset ht (convex_collarPiece F C₀ 0 1 t ⟨hxt, hx.2⟩ ⟨hyt, hy.2⟩
        (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r))
    let γ : Path (⟨_, hS x hx⟩ : ↥(T.simplex C)ᶜ) ⟨_, hS y hy⟩ :=
      { toFun := fun r => ⟨T'.homeo ⟨_, (hseg r r.2).1⟩, hS _ (hseg r r.2)⟩
        continuous_toFun := (T'.homeo.continuous.comp
          (Continuous.subtype_mk (by fun_prop) _)).subtype_mk _
        source' := by simp
        target' := by simp }
    have hγ : ∀ r, (γ r : M) ∈ T.simplex s := fun r => by
      refine (Triangulation.mem_simplex_iff_weights _).2
        ⟨T.weights_mem_stdSimplex _, fun i hi => ?_⟩
      have hw : T'.weights (γ r : M) = (1 - (r : ℝ)) • x + (r : ℝ) • y := by
        simp [γ, Triangulation.weights]
      rw [h.weights_eq, Finset.sum_apply, hw]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : v ∈ t
      · simp [simplexBarycentre, show i ∉ F v from fun hiv => hi (hts v hv hiv)]
      · simp [hxt.2 v hv, hyt.2 v hv]
    funext i
    rw [straightEdgeChain, hsubY _ (range_subset_iff.2 fun r => collarPiece_subset ht
        (straightSimplex_mem (convex_collarPiece F C₀ 0 1 t)
          (fun j => by fin_cases j <;> [exact ⟨hxt, hx.2⟩; exact ⟨hyt, hy.2⟩]) r)),
      hψ, hW s hs _ _ γ hγ i]
    have he : ∀ g : C(stdSimplex ℝ (Fin 2), ↥Y),
        (∀ r, (g r).1 = (1 - r 1) • x + r 1 • y) →
        f.comp g = Hurewicz.pathSimplex (γ.map e.symm.continuous) := fun g hg =>
      ContinuousMap.ext fun r => by
        simp [f, γ, Hurewicz.pathSimplex, hg]
        rfl
    rw [he _ fun r => ?_]
    · simp [Hurewicz.pathSimplex]
    have hr := stdSimplex.sum_eq_one r
    rw [Fin.sum_univ_two] at hr
    simp [straightSimplex_apply, Fin.sum_univ_two, show r 0 = 1 - r 1 by linarith]

open Classical in
/-- When the circles of the discs of a tube tend to a component of the subcomplex, a parameter
that is not a zero of that component of the link twists the sum round some dual cycle at it. -/
theorem IsFlagSubdivision.exists_dualCycle_exponentChar_ne_one_of_tube [T2Space M]
    (h : T.IsFlagSubdivision T' F)
    (hor : IsOrientableManifold 3 M) (hb : manifoldBoundary 3 M = ∅)
    (hC : ∀ s ∈ T.complex.faces, s ⊆ C → s.card ≤ 2) (hC₀ : C₀ ⊆ C)
    (hclosed : ∀ s ∈ T.complex.faces, s ⊆ C → (s ∩ C₀).Nonempty → s ⊆ C₀)
    {L : Link} (e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ)
    {W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    {θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
      (∀ t, (γ t : M) ∈ T.simplex s) → ∀ i, W x y i =
        -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) + θ y i - θ x i)
    (pt : Finset (Fin T.numVertices) → ↥(T.simplex C)ᶜ)
    (hpt : ∀ g, IsMiddleFace T.complex.faces C g → (pt g : M) ∈ T.simplex g)
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hτ : L.IsOpenTubeFamily τ)
    (j : Fin L.numComponents) (G : C(ℝ × ℝ, M)) (hG₀ : ∀ t, G (0, t) ∈ T.simplex C₀)
    (hG : ∀ r t : ℝ, 0 < r → ∀ hx : toSphereThree (τ j (0, (r : ℂ) * unitPoint t)) ∈ L.sphereImageᶜ,
      (e ⟨_, hx⟩ : M) = G (r, t))
    {u : Fin L.numComponents → ℂ} (hu : Complex.exp (2 * u j) ≠ 1) :
    ∃ k τ, IsDualCycle T.complex.faces C k τ ∧ (∀ i, τ i ∩ C ⊆ C₀) ∧
      exponentChar u (cycleSum (fun g g' => W (pt g) (pt g')) k τ) ≠ 1 := by
  set D := Finset.univ.filter fun v => ¬F v ⊆ C₀
  have hzero : ∀ q, T'.offWeight D q = 0 ↔ q ∈ T.simplex C₀ := fun q =>
    h.offWeight_eq_zero_iff C₀ q
  -- a radius whose circle lies in the collar
  obtain ⟨c, hc, hlt⟩ : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (0 : ℝ) 1, T'.offWeight D (G (c, t)) < 1 := by
    have hopen : IsOpen ((fun p : ℝ × ℝ => T'.offWeight D (G p)) ⁻¹' Iio 1) :=
      isOpen_Iio.preimage ((T'.continuous_offWeight D).comp G.continuous)
    obtain ⟨U, V, hU, -, h0U, hV, hUV⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0 : ℝ)))
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hopen (fun p hp => by
        rw [mem_preimage, mem_Iio, show p = (0, p.2) from Prod.ext hp.1 rfl, (hzero _).2 (hG₀ _)]
        exact zero_lt_one)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU 0 (h0U rfl)
    exact ⟨r / 2, half_pos hr, fun t ht => hUV ⟨hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr), hV ht⟩⟩
  have hτ' : L.IsOpenTubeFamily fun i => τ i ∘ tubeScale c := hτ.scale hc.ne'
  set δ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => (τ j ∘ tubeScale c) (0, unitPoint t)
  have hd : ∀ i, AreDisjointLoops δ (L.curve i) := fun i => hτ'.areDisjointLoops_tubeMeridian j i
  have hδ : ∀ t, δ t = τ j (0, (c : ℂ) * unitPoint t) := fun t => by
    simp [δ, Complex.real_smul]
  have hout : ∀ t, toSphereThree (δ t) ∈ L.sphereImageᶜ := fun t ht => by
    obtain ⟨x, hx, hxt⟩ := ht
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hx
    exact (hd i).apply_ne t s ((isOpenEmbedding_toSphereThree.injective hxt).symm.trans hs.symm)
  let p : Path (⟨_, hout 0⟩ : ↥(L.sphereImage)ᶜ) ⟨_, hout 0⟩ :=
    { toFun := fun t => ⟨toSphereThree (δ t), hout t⟩
      continuous_toFun := (isOpenEmbedding_toSphereThree.continuous.comp
        ((hd j).contDiff_left.continuous.comp continuous_subtype_val)).subtype_mk _
      source' := rfl
      target' := Subtype.ext (congrArg toSphereThree (by simpa using (hd j).periodic_left 0)) }
  have hlk : (fun i => L.linkingCocycle i (Hurewicz.pathSimplex p)) = Pi.single j (1 : ℤ) ∨
      (fun i => L.linkingCocycle i (Hurewicz.pathSimplex p)) = Pi.single j (-1 : ℤ) := by
    have hbij : Bijective (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ j ∘ tubeScale c) 0) := by
      rw [show differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ j ∘ tubeScale c) 0 =
        fderiv ℝ (τ j ∘ tubeScale c) 0 from mfderiv_eq_fderiv]
      exact hτ'.deriv_bijective j 0
    rcases preservesOrientationAt_or_neg (o := coverManifoldOrientation)
      (o' := standardOrientation 3) hbij with hp | hp
    · refine .inl (funext fun i => ?_)
      rw [L.linkingCocycle_pathSimplex_eq_linkingNumber i p (hd i) fun t => rfl,
        hτ'.linkingNumber_tubeMeridian_of_positive hp (hd i), Pi.single_apply]
    · refine .inr (funext fun i => ?_)
      rw [L.linkingCocycle_pathSimplex_eq_linkingNumber i p (hd i) fun t => rfl,
        hτ'.linkingNumber_tubeMeridian_of_negative hp (hd i), Pi.single_apply]
  refine h.exists_dualCycle_exponentChar_ne_one hor hb hC hC₀ hclosed e hW pt hpt p (fun t => ?_)
    fun hone => hu ?_
  · have hpt' : (e (p t) : M) = G (c, t) := by
      have h' := hG c t hc (hδ t ▸ hout t)
      simp only [← hδ] at h'
      exact h'
    refine ⟨(Finset.sum_nonneg fun v _ => (T'.weights_mem_stdSimplex _).1 v).lt_of_ne
      fun e0 => (e (p t)).2 ?_, hpt' ▸ hlt t t.2⟩
    exact (Triangulation.mem_simplex_iff_weights _).2 (closedSimplex_mono hC₀
      ((Triangulation.mem_simplex_iff_weights _).1 ((hzero _).1 e0.symm)))
  · rcases hlk with e' | e' <;>
      rw [e', Units.ext_iff, coe_exponentChar, Units.val_one,
        Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp), Pi.single_eq_same] at hone
    · simpa using hone
    · simpa [Complex.exp_neg] using hone

end Canon.SmoothTriangulation

end
