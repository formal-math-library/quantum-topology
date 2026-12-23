import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.LinkArcs
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.GradedExclusion
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkedCube
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkedLinkDiagram
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Projection
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowRestriction
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StrictExclusion

/-!
# Excluding the added marks is a quasi-isomorphism

For every marking of a link diagram the homomorphism that excludes all marks but one on each edge
and circle commutes with the factorizations and with the edges of the cube, keeps the degrees,
is onto the cycles of each degree, and its kernel is acyclic.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D) (hμ : ∀ k, 0 < μ.circleMarks k) (n : ℕ)

/-- The ring of a marking of a link diagram as the polynomials in its marks. -/
def plainEquiv : μ.Ring ≃+* MvPolynomial μ.InternalMark ℚ :=
  MvPolynomial.mapEquiv _ (isEmptyRingEquiv ℚ (Fin 0))

lemma coeff_plainEquiv (f : μ.Ring) (a : μ.InternalMark →₀ ℕ) :
    (μ.plainEquiv f).coeff a = (f.coeff a).coeff 0 := by
  rw [plainEquiv, mapEquiv_apply, coeff_map]
  rfl

lemma collapse_eq (f : μ.Ring) : μ.collapse f = rename μ.toMark (μ.plainEquiv f) := by
  suffices h : μ.collapse = (rename μ.toMark : _ →ₐ[ℚ] MarkRing D).toRingHom.comp
      μ.plainEquiv.toRingHom from RingHom.congr_fun h f
  refine MvPolynomial.ringHom_ext (fun r => ?_) fun m => ?_
  · obtain ⟨q, rfl⟩ := MvPolynomial.C_surjective (Fin 0) r
    simp [collapse, plainEquiv, MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.coeff_zero_C q).symm
  · simp [collapse, plainEquiv]

lemma collapse_eq_zero_iff (f : μ.Ring) : μ.collapse f = 0 ↔ rename μ.toMark f = 0 := by
  have hmap : μ.collapse f = MvPolynomial.mapEquiv _ (isEmptyRingEquiv ℚ (Fin 0))
      (rename μ.toMark f) := by
    rw [μ.collapse_eq, plainEquiv, mapEquiv_apply, mapEquiv_apply, map_rename]
  rw [hmap, map_eq_zero_iff _ (RingEquiv.injective _)]

lemma collapse_X (m : μ.InternalMark) : μ.collapse (X m) = X (μ.toMark m) := by
  simp [collapse]

include hμ in
lemma collapse_surjective : Function.Surjective μ.collapse := fun g => by
  have h : Function.Surjective μ.toMark := fun m => by
    rcases m with ⟨y, hy⟩ | f
    · exact ⟨_, μ.toMark_firstMark hμ (.inl ⟨y, hy⟩)⟩
    · exact ⟨_, μ.toMark_firstMark hμ (.inr f)⟩
  obtain ⟨g', rfl⟩ := rename_surjective _ h g
  exact ⟨μ.plainEquiv.symm g', by rw [μ.collapse_eq, RingEquiv.apply_symm_apply]⟩

/-- The mark next to a slot lies on the edge at the slot. -/
lemma collapse_slotVariable (y : Fin D.numCrossings × Fin 4) :
    μ.collapse (μ.slotVariable y) = X (markAt D y) := by
  have key : ∀ (x : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram D)) (p : μ.Ring),
      p ∈ μ.edgePoints x → ∀ (z : Fin D.numCrossings × Fin 4) (hz : D.isOutgoing z = true),
        x.1 = .inl z → μ.collapse p = X (.inl ⟨z, hz⟩) := by
    rintro ⟨x, hx⟩ p hp z hz rfl
    rw [μ.edgePoints_ofLink, List.mem_ofFn] at hp
    obtain ⟨k, rfl⟩ := hp
    exact μ.collapse_X _
  by_cases h : D.isOutgoing y = true
  · rw [markAt, dif_pos h]
    refine (congrArg μ.collapse (dif_pos (show isSource (VirtualTangleDiagram.ofLinkDiagram D)
      (.inl y) = true from h))).trans ?_
    exact key _ _ (List.head_mem _) y h rfl
  · rw [markAt, dif_neg h]
    refine (congrArg μ.collapse (dif_neg (show ¬ isSource (VirtualTangleDiagram.ofLinkDiagram D)
      (.inl y) = true from h))).trans ?_
    exact key _ _ (List.getLast_mem _) _ _ rfl

lemma collapse_cornerVariable (c : Fin D.numCrossings) (k : Fin 4) :
    μ.collapse (μ.cornerVariable c k) = cornerVariable D c k :=
  μ.collapse_slotVariable _

lemma collapse_arc (j : Fin μ.arcs.length) :
    μ.collapse (μ.arcs.get j).1 = μ.collapse (μ.arcs.get j).2 := by
  obtain ⟨m, -, hm⟩ := μ.mem_arcs.1 (List.get_mem μ.arcs j)
  rw [hm]
  rcases m with ⟨⟨y | i, hy⟩, k⟩ | ⟨f, k⟩
  · simp only [arcOfMark, neighbour]
    rw [μ.collapse_X, μ.collapse_X]
    rfl
  · exact i.elim0
  · simp only [arcOfMark, neighbour]
    rw [μ.collapse_X, μ.collapse_X]
    rfl

lemma collapse_circleRow (f : Fin D.numFreeCircles) :
    μ.collapse (μ.arcs.get (μ.circleRow hμ f)).1 = X (.inr f) ∧
      μ.collapse (μ.arcs.get (μ.circleRow hμ f)).2 = X (.inr f) := by
  have h := μ.circleRow_get hμ f
  rw [show μ.arcs.get (μ.circleRow hμ f) = _ from h]
  exact ⟨μ.collapse_X _, μ.collapse_X _⟩

variable (s : Finset (Fin (VirtualTangleDiagram.ofLinkDiagram D).numCrossings))

lemma collapse_first (r : Fin (numRows D)) :
    μ.collapse (μ.first n s (μ.keptRow hμ r)) = resolutionFirst D n s r := by
  induction r using Fin.addCases with
  | left r =>
    refine (congrArg μ.collapse ((congrArg (μ.first n s) (Fin.append_left _ _ r)).trans
      (Fin.append_left _ _ r))).trans (Eq.trans ?_ (Fin.append_left _ _ r).symm)
    exact Marking.map_crossingFirst μ.collapse n
      (μ.collapse_cornerVariable (finProdFinEquiv.symm r).1) _
  | right f =>
    refine (congrArg μ.collapse ((congrArg (μ.first n s) (μ.keptRow_natAdd hμ f)).trans
      (Fin.append_right _ _ _))).trans (Eq.trans ?_ (Fin.append_right _ _ f).symm)
    rw [map_arcPolynomial]
    exact congrArg₂ (arcPolynomial n) (μ.collapse_circleRow hμ f).1 (μ.collapse_circleRow hμ f).2

lemma collapse_second (r : Fin (numRows D)) :
    μ.collapse (μ.second s (μ.keptRow hμ r)) = resolutionSecond D s r := by
  induction r using Fin.addCases with
  | left r =>
    refine (congrArg μ.collapse ((congrArg (μ.second s) (Fin.append_left _ _ r)).trans
      (Fin.append_left _ _ r))).trans (Eq.trans ?_ (Fin.append_left _ _ r).symm)
    exact Marking.map_crossingSecond μ.collapse
      (μ.collapse_cornerVariable (finProdFinEquiv.symm r).1) _
  | right f =>
    refine (congrArg μ.collapse ((congrArg (μ.second s) (μ.keptRow_natAdd hμ f)).trans
      (Fin.append_right _ _ _))).trans (Eq.trans ?_ (Fin.append_right _ _ f).symm)
    rw [map_sub, μ.collapse_arc, sub_self]

lemma collapse_second_of_notMem (r : Fin μ.numRows) (hr : r ∉ Set.range (μ.keptRow hμ)) :
    μ.collapse (μ.second s r) = 0 := by
  induction r using Fin.addCases with
  | left r => exact absurd ⟨Fin.castAdd _ r, Fin.append_left _ _ r⟩ hr
  | right j =>
    refine (congrArg μ.collapse (Fin.append_right _ _ j)).trans ?_
    rw [map_sub, μ.collapse_arc, sub_self]

lemma rowDegree_keptRow (r : Fin (numRows D)) :
    μ.rowDegree n s (μ.keptRow hμ r) = rowDegree D n s r := by
  induction r using Fin.addCases with
  | left r =>
    refine ((congrArg (μ.rowDegree n s) (Fin.append_left _ _ r)).trans
      (Fin.append_left _ _ r)).trans (Eq.trans ?_ (Fin.append_left _ _ r).symm)
    rfl
  | right f =>
    refine ((congrArg (μ.rowDegree n s) (μ.keptRow_natAdd hμ f)).trans
      (Fin.append_right _ _ _)).trans (Eq.trans ?_ (Fin.append_right _ _ f).symm)
    rfl

/-- The rows kept, as an embedding. -/
def keptEmbedding : Fin (numRows D) ↪ Fin μ.numRows :=
  ⟨μ.keptRow hμ, (μ.keptRow_strictMono hμ).injective⟩

/-- The exclusion of the added marks in one resolution. -/
def forgetResolution : (Finset (Fin μ.numRows) → μ.Ring) →ₗ[ℚ] ResolutionChain D where
  toFun v S := μ.collapse (v (S.map (μ.keptEmbedding hμ)))
  map_add' v w := by funext S; simp
  map_smul' q v := by
    funext S
    exact map_rat_smul μ.collapse.toAddMonoidHom q _

lemma forget_apply (v : μ.Chain) (t : Finset (Fin D.numCrossings)) :
    μ.forget hμ v t = μ.forgetResolution hμ (v t) := by
  funext S
  show μ.collapse (v t (S.image _)) = μ.collapse (v t (S.map _))
  rw [Finset.map_eq_image]
  rfl

lemma forgetResolution_surjective : Function.Surjective (μ.forgetResolution hμ) := by
  classical
  intro w
  choose g hg using μ.collapse_surjective hμ
  refine ⟨fun T => g (w (T.preimage _ (μ.keptEmbedding hμ).injective.injOn)), funext fun S => ?_⟩
  show μ.collapse _ = w S
  rw [hg, Finset.preimage_map]

lemma forgetResolution_koszulDifferential (v : Finset (Fin μ.numRows) → μ.Ring) :
    μ.forgetResolution hμ (koszulDifferential (μ.first n s) (μ.second s) v) =
      resolutionDifferential D n s (μ.forgetResolution hμ v) := by
  funext S
  refine (map_koszulDifferential_map μ.collapse.toAddMonoidHom (μ.keptEmbedding hμ)
    (μ.keptRow_strictMono hμ) (fun r hr x => ?_) v S).trans ?_
  · show μ.collapse (_ * _) = 0
    rw [map_mul, μ.collapse_second_of_notMem hμ s r hr, zero_mul]
  · show _ = (∑ i ∈ S, koszulSign (S.erase i) i * resolutionFirst D n s i *
        μ.forgetResolution hμ v (S.erase i)) +
      ∑ i ∈ Sᶜ, koszulSign S i * resolutionSecond D s i * μ.forgetResolution hμ v (insert i S)
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)
    · show _ • μ.collapse (_ * _) = _
      rw [map_mul]
      erw [μ.collapse_first hμ n s i]
      rw [koszulSign, zsmul_eq_mul, ← mul_assoc]
      push_cast
      rfl
    · show _ • μ.collapse (_ * _) = _
      rw [map_mul]
      erw [μ.collapse_second hμ s i]
      rw [koszulSign, zsmul_eq_mul, ← mul_assoc]
      push_cast
      rfl

lemma koszulDifferential_sq_eq_zero (v : Finset (Fin μ.numRows) → μ.Ring) :
    koszulDifferential (μ.first n s) (μ.second s)
      (koszulDifferential (μ.first n s) (μ.second s) v) = 0 := by
  rw [koszulDifferential_sq, Marking.sum_first_mul_second]
  simp [boundaryPotential]

lemma hasAcyclicKernel_forgetResolution :
    HasAcyclicKernel ((koszulDifferential (μ.first n s) (μ.second s)).restrictScalars ℚ)
      (μ.forgetResolution hμ) := by
  classical
  intro v hv hΦ
  obtain ⟨p, e, he, hrange, hreg⟩ := μ.exists_excludedRows hμ
  have hS : ∀ S, (∀ i, e i ∉ S) → ∃ T, S = Finset.map (μ.keptEmbedding hμ) T := fun S hS =>
    ⟨S.preimage _ (μ.keptEmbedding hμ).injective.injOn, by
      rw [Finset.map_eq_image, Finset.image_preimage, Finset.filter_true_of_mem]
      intro r hr
      by_contra h
      obtain ⟨i, rfl⟩ := (hrange r).2 h
      exact hS i hr⟩
  let φ : μ.Ring →ₗ[ℚ] MarkRing D :=
    { toFun := μ.collapse
      map_add' := map_add _
      map_smul' := fun q x => map_rat_smul μ.collapse.toAddMonoidHom q x }
  obtain ⟨u, hu, huv⟩ := exists_boundary_of_regular_rows he (hreg s).1
    (a := μ.first n s) (by
      rw [Marking.sum_first_mul_second]
      simp [boundaryPotential]) φ
    (fun x => (μ.collapse_eq_zero_iff x).trans ((hreg s).2 x)) v hv fun S hS' => by
      obtain ⟨T, rfl⟩ := hS S hS'
      exact congrFun hΦ T
  refine ⟨u, funext fun T => hu _ fun i hi => ?_, huv⟩
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 hi
  exact (hrange _).1 ⟨i, rfl⟩ ⟨t, ht⟩

/-- The chains of one resolution as chains over the polynomials in the marks. -/
def plainChain : (Finset (Fin μ.numRows) → μ.Ring) ≃ₗ[ℚ]
    (Finset (Fin μ.numRows) → MvPolynomial μ.InternalMark ℚ) :=
  LinearEquiv.piCongrRight fun _ =>
    { μ.plainEquiv.toAddEquiv with
      map_smul' := fun q x => map_rat_smul μ.plainEquiv.toAddMonoidHom q x }

/-- The chains of one parity and degree in one resolution, without its shift. -/
def resolutionChains (p : ZMod 2) (j : ℤ) : Submodule ℚ (Finset (Fin μ.numRows) → μ.Ring) :=
  (columnPart (μ.rowDegree n s) (-(s.card : ℤ)) p j).comap (μ.plainChain).toLinearMap

lemma plainChain_koszulDifferential (v : Finset (Fin μ.numRows) → μ.Ring) :
    μ.plainChain (koszulDifferential (μ.first n s) (μ.second s) v) =
      koszulDifferential (μ.plainEquiv ∘ μ.first n s) (μ.plainEquiv ∘ μ.second s)
        (μ.plainChain v) :=
  funext fun S => map_koszulDifferential μ.plainEquiv.toRingHom _ _ v S

lemma hasDegree_plainEquiv {f : μ.Ring} {d : ℤ} (h : HasTotalDegree f d) :
    HasDegree (μ.plainEquiv f) d := fun a ha => by
  rw [μ.coeff_plainEquiv] at ha
  simpa using h a 0 ha

lemma hasDegree_plain_rows (r : Fin μ.numRows) :
    HasDegree ((μ.plainEquiv ∘ μ.first n s) r) ((n + 1 : ℤ) - μ.rowDegree n s r) ∧
      HasDegree ((μ.plainEquiv ∘ μ.second s) r) ((n + 1 : ℤ) + μ.rowDegree n s r) :=
  (Marking.hasTotalDegree_rows μ n s r).imp μ.hasDegree_plainEquiv μ.hasDegree_plainEquiv

/-- In each parity and degree the exclusion maps onto and induces a bijection in cohomology. -/
theorem isPartExclusion_forgetResolution (p : ZMod 2) (j : ℤ) :
    IsPartExclusion ((koszulDifferential (μ.first n s) (μ.second s)).restrictScalars ℚ)
      (resolutionDifferential D n s) (μ.forgetResolution hμ)
      (μ.resolutionChains n s p j) (μ.resolutionChains n s (p + 1) (j - (n + 1)))
      (resolutionPart D n s p j) (resolutionPart D n s (p + 1) (j - (n + 1))) := by
  let κ := μ.plainChain
  let π := fun (q : ZMod 2) (i : ℤ) =>
    κ.symm.toLinearMap ∘ₗ columnProjection (μ.rowDegree n s) (-(s.card : ℤ)) q i ∘ₗ κ.toLinearMap
  have hmem : ∀ q i v, π q i v ∈ μ.resolutionChains n s q i := fun q i v => by
    show κ (κ.symm _) ∈ columnPart _ _ q i
    rw [LinearEquiv.apply_symm_apply]
    exact columnProjection_mem q i _
  have hfix : ∀ q i, ∀ v ∈ μ.resolutionChains n s q i, π q i v = v := fun q i v hv => by
    show κ.symm (columnProjection _ _ q i (κ v)) = v
    rw [columnProjection_of_mem (show κ v ∈ _ from hv), if_pos ⟨rfl, rfl⟩,
      LinearEquiv.symm_apply_apply]
  have hΦ : ∀ q i v, μ.forgetResolution hμ (π q i v) =
      partProjection D n s q i (μ.forgetResolution hμ v) := fun q i v => by
    funext S
    show μ.collapse (μ.plainEquiv.symm (columnProjection _ _ q i (κ v) _)) = _
    rw [μ.collapse_eq, RingEquiv.apply_symm_apply, rename_columnProjection μ.toMark
      (μ.keptEmbedding hμ) (μ.rowDegree_keptRow hμ n s) q i (κ v) S]
    refine congrArg (fun w => columnProjection _ _ q i w S) (funext fun T => ?_)
    exact (μ.collapse_eq _).symm
  have hd : ∀ q i v, koszulDifferential (μ.first n s) (μ.second s) (π q i v) =
      π (q + 1) (i + (n + 1)) (koszulDifferential (μ.first n s) (μ.second s) v) := fun q i v => by
    apply κ.injective
    show κ _ = κ (κ.symm (columnProjection _ _ _ _ (κ _)))
    rw [μ.plainChain_koszulDifferential, LinearEquiv.apply_symm_apply,
      μ.plainChain_koszulDifferential]
    show koszulDifferential _ _ (κ (κ.symm _)) = _
    rw [LinearEquiv.apply_symm_apply]
    exact koszulDifferential_columnProjection (fun r => (μ.hasDegree_plain_rows n s r).1)
      (fun r => (μ.hasDegree_plain_rows n s r).2) q i _
  refine isPartExclusion_of_projection (π₀ := π p j) (π₁ := π (p + 1) (j - (n + 1)))
    (π₂ := π (p + 1) (j + (n + 1)))
    (π₀' := partProjection D n s p j) (π₁' := partProjection D n s (p + 1) (j - (n + 1)))
    (μ.koszulDifferential_sq_eq_zero n s) (μ.forgetResolution_koszulDifferential hμ n s)
    (μ.hasAcyclicKernel_forgetResolution hμ n s) (μ.forgetResolution_surjective hμ)
    (hmem p j) (hfix p j) (hΦ p j) (hmem _ _) (hfix _ _) (hΦ _ _)
    (fun y => partProjection_mem _ _ y)
    (fun y hy => (partProjection_of_mem hy).trans (if_pos ⟨rfl, rfl⟩))
    (fun y => partProjection_mem _ _ y)
    (fun y hy => (partProjection_of_mem hy).trans (if_pos ⟨rfl, rfl⟩))
    (fun v => ?_) (hd p j) (fun v hv => ?_)
  · refine (hd _ _ v).trans ?_
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, sub_add_cancel]
    rfl
  · show π _ _ (koszulDifferential _ _ v) = koszulDifferential _ _ v
    rw [← hd, hfix p j v hv]

/-! ### The cube -/

/-- A chain has a given parity and degrees if each of its resolutions has them. -/
lemma mem_part_iff {p : ZMod 2} {i j : ℤ} {v : μ.Chain} :
    v ∈ μ.part n p i j ↔ ∀ t : Finset (Fin (VirtualTangleDiagram.ofLinkDiagram D).numCrossings),
      (resolutionHeight D t ≠ i → v t = 0) ∧
      v t ∈ μ.resolutionChains n t p (j - resolutionShift n D t) := by
  constructor
  · intro h t
    refine ⟨fun hi => funext fun S => MvPolynomial.ext _ _ fun a =>
      MvPolynomial.ext _ _ fun b => ?_, fun S a ha => ?_⟩
    · by_contra hne
      exact hi (h t S a b (by simpa using hne)).2.1
    · have ha' : ((v t S).coeff a).coeff 0 ≠ 0 := (μ.coeff_plainEquiv (v t S) a).symm.trans_ne ha
      obtain ⟨h₁, -, h₃⟩ := h t S a 0 ha'
      exact ⟨h₁, (show ∀ a b c d : ℤ, a + b - c + d = j → a + (b + -c) = j - d by
        intros; omega) _ _ _ _ h₃⟩
  · intro h t S a b hne
    obtain rfl : b = 0 := Subsingleton.elim _ _
    obtain ⟨h₁, h₂⟩ := h t
    obtain ⟨h₃, h₄⟩ := h₂ S a ((μ.coeff_plainEquiv (v t S) a).trans_ne hne)
    refine ⟨h₃, ?_, (show ∀ a b c d : ℤ, a + (b + -c) = j - d → a + b - c + d = j by
      intros; omega) _ _ _ _ h₄⟩
    by_contra hi
    exact hne (by rw [h₁ hi]; simp)

lemma forget_totalDifferential_eq (v : μ.Chain) :
    μ.forget hμ (μ.totalDifferential n v) = factorizationDifferential n D (μ.forget hμ v) := by
  funext t
  rw [μ.forget_apply hμ]
  refine (μ.forgetResolution_koszulDifferential hμ n t (v t)).trans ?_
  rw [← μ.forget_apply hμ]
  rfl

lemma forget_edgeDifferential_eq (v : μ.Chain) :
    μ.forget hμ (μ.edgeDifferential n v) = linkCubeDifferential n D (μ.forget hμ v) := by
  classical
  funext t
  rw [μ.forget_apply hμ, linkCubeDifferential_apply]
  show μ.forgetResolution hμ ((∑ c, if (c ∈ t ↔ D.isPositive c = false) then _ else 0 :
    μ.Chain →ₗ[ℚ] _) v) = _
  rw [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c ∈ t ↔ D.isPositive c = false
  · rw [if_pos hc, if_pos hc, LinearMap.smul_apply, map_smul]
    refine congrArg₂ (· • ·) (by simp [Marking.edgeSign]; rfl) (funext fun S => ?_)
    refine (PairMap.map_map_embedding μ.collapse (μ.keptEmbedding hμ)
      (fun d u => Fin.ext (μ.keptRow_castAdd hμ (finProdFinEquiv (d, u)))) c
      (U' := if D.isPositive c then
          chiOne n (cornerVariable D c 0) (cornerVariable D c 1) (cornerVariable D c 2)
            (cornerVariable D c 3)
        else chiZero n (cornerVariable D c 0) (cornerVariable D c 1) (cornerVariable D c 2)
            (cornerVariable D c 3)) (fun q => ?_) (v (symmDiff t {c})) S).trans ?_
    · exact (Marking.map_chi μ.collapse n hc (μ.collapse_cornerVariable c) q).symm
    · rw [μ.forget_apply hμ]
      rfl
  · rw [if_neg hc, if_neg hc]
    exact map_zero _

lemma forget_mem_cubePart {p : ZMod 2} {i j : ℤ} {v : μ.Chain} (hv : v ∈ μ.part n p i j) :
    μ.forget hμ v ∈ cubePart n D p i j := fun t => by
  obtain ⟨h₁, h₂⟩ := (μ.mem_part_iff n).1 hv t
  rw [μ.forget_apply hμ]
  exact ⟨fun hi => by rw [h₁ hi, map_zero],
    (μ.isPartExclusion_forgetResolution hμ n t p _).map_part ▸ Submodule.mem_map_of_mem h₂⟩

/-- Every homogeneous cycle of the factorizations has a homogeneous cycle over it. -/
theorem exists_forget_eq {p : ZMod 2} {i j : ℤ} {w : CubeChain D} (hw : w ∈ cubePart n D p i j)
    (hw' : factorizationDifferential n D w = 0) :
    ∃ v ∈ μ.part n p i j, μ.forget hμ v = w ∧ μ.totalDifferential n v = 0 := by
  classical
  have h : ∀ t, ∃ x, ((resolutionHeight D t ≠ i → x = 0) ∧
      x ∈ μ.resolutionChains n t p (j - resolutionShift n D t)) ∧
      μ.forgetResolution hμ x = w t ∧
      koszulDifferential (μ.first n t) (μ.second t) x = 0 := by
    intro t
    by_cases hi : resolutionHeight D t = i
    swap
    · exact ⟨0, ⟨fun _ => rfl, zero_mem _⟩, by rw [map_zero, (hw t).1 hi], map_zero _⟩
    have hE := μ.isPartExclusion_forgetResolution hμ n t p (j - resolutionShift n D t)
    obtain ⟨z, hz⟩ := hE.homologyMap_bijective.2
      (Submodule.Quotient.mk ⟨w t, (hw t).2, congrFun hw' t⟩)
    obtain ⟨⟨x, hx₀, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨y, hy, hyx⟩ := (Submodule.Quotient.eq _).1 hz
    obtain ⟨u, hu, rfl⟩ : y ∈ Submodule.map (μ.forgetResolution hμ) _ := hE.map_prev.symm ▸ hy
    refine ⟨x - koszulDifferential (μ.first n t) (μ.second t) u,
      ⟨fun h => absurd hi h, sub_mem hx₀ (hE.d_prev u hu)⟩, ?_, ?_⟩
    · rw [map_sub]
      refine sub_eq_iff_eq_add.2 ?_
      refine Eq.trans ?_ (congrArg (w t + ·) (μ.forgetResolution_koszulDifferential hμ n t u).symm)
      have e : resolutionDifferential D n t (μ.forgetResolution hμ u) =
          μ.forgetResolution hμ x - w t := hyx
      rw [e, add_sub_cancel]
    · have e : koszulDifferential (μ.first n t) (μ.second t) x = 0 := hx
      rw [map_sub, e, zero_sub, neg_eq_zero]
      exact μ.koszulDifferential_sq_eq_zero n t u
  choose x hx hxw hxd using h
  exact ⟨x, (μ.mem_part_iff n).2 hx,
    funext fun t => (μ.forget_apply hμ x t).trans (hxw t), funext hxd⟩

/-- A cycle over a boundary is a boundary. -/
theorem mem_range_of_forget_mem_range {v : μ.Chain} (hv : μ.totalDifferential n v = 0)
    (h : μ.forget hμ v ∈ LinearMap.range (factorizationDifferential n D)) :
    v ∈ LinearMap.range (μ.totalDifferential n) := by
  obtain ⟨w, hw⟩ := h
  have h' : ∀ t, ∃ u, koszulDifferential (μ.first n t) (μ.second t) u = v t := fun t => by
    obtain ⟨y, hy⟩ := μ.forgetResolution_surjective hμ (w t)
    obtain ⟨u, -, hu⟩ := μ.hasAcyclicKernel_forgetResolution hμ n t
      (v t - koszulDifferential (μ.first n t) (μ.second t) y)
      (show koszulDifferential (μ.first n t) (μ.second t) (_ - _) = 0 by
        rw [map_sub, μ.koszulDifferential_sq_eq_zero, sub_zero]
        exact congrFun hv t)
      (by
        rw [map_sub, μ.forgetResolution_koszulDifferential hμ, hy, sub_eq_zero]
        exact (μ.forget_apply hμ v t).symm.trans (congrFun hw t).symm)
    refine ⟨u + y, ?_⟩
    rw [map_add, show koszulDifferential (μ.first n t) (μ.second t) u = _ from hu, sub_add_cancel]
  choose u hu using h'
  exact ⟨u, funext hu⟩

/-- The edges of the marked cube commute with its factorizations. -/
lemma totalDifferential_edgeDifferential_comm (v : μ.Chain) :
    μ.totalDifferential n (μ.edgeDifferential n v) =
      μ.edgeDifferential n (μ.totalDifferential n v) := by
  classical
  funext t
  show (koszulDifferential (μ.first n t) (μ.second t)).restrictScalars ℚ
      ((∑ c, if (c ∈ t ↔ D.isPositive c = false) then _ else 0 : μ.Chain →ₗ[ℚ] _) v) =
    (∑ c, if (c ∈ t ↔ D.isPositive c = false) then _ else 0 : μ.Chain →ₗ[ℚ] _)
      (μ.totalDifferential n v)
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c ∈ t ↔ D.isPositive c = false
  · rw [if_pos hc, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    exact congrArg _ (Marking.neighbourMap_koszulDifferential μ n t c (v (symmDiff t {c})))
  · rw [if_neg hc]
    exact map_zero _

end Canon.LinkHomology.KhovanovRozansky.LinkMarking

end
