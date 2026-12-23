/-
Generators of the fundamental group of a space covered by images of a compact convex set.
-/
import Canon.Lemmas.FundamentalGroup.HomeomorphAut
import Canon.Lemmas.FundamentalGroup.PathClassCancel
import Canon.Lemmas.FundamentalGroup.PunctureLoops
import Canon.Lemmas.Surface.PuncturedExtensionCovers
import Mathlib.Analysis.Convex.Contractible

/-!
# The fundamental group of a space covered by images of a convex set

Let finitely many maps of a compact convex set, all with the same value `b` at one point `r₀`,
cover a Hausdorff space in which every point has a neighbourhood where paths with equal ends are
homotopic.  A spoke goes from `b` along the image of a segment starting at `r₀`.  Where two maps
agree, two spokes close up to a switch loop, and the switch loops generate the fundamental group.
A switch loop does not change along a segment on which the two maps agree.

## Main results

* `QuantisationTheory.HyperellipticKernel.exists_nhd_homotopic`: such neighbourhoods in a surface.
* `QuantisationTheory.HyperellipticKernel.eq_top_of_switchClass_mem`: switch loops generate.
* `QuantisationTheory.HyperellipticKernel.switchClass_eq_of_segment`: constancy along segments.
-/

open Set Topology Metric

noncomputable section

namespace QuantisationTheory.HyperellipticKernel

/-- In a surface every point has an open neighbourhood in which paths with the same ends are
homotopic. -/
theorem exists_nhd_homotopic {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] (x : M) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ ∀ (u v : M) (p q : Path u v),
      (∀ t, p t ∈ W) → (∀ t, q t ∈ W) → p.Homotopic q := by
  obtain ⟨ι, hι, hι0, -⟩ := FundamentalGroup.exists_plane_nhd isOpen_univ (mem_univ x)
  refine ⟨range ι, hι.isOpen_range, ⟨0, hι0⟩, fun u v p q hp hq =>
    Path.Homotopic.of_forall_mem_of_isSimplyConnected ?_ p q hp hq⟩
  rw [← image_univ, hι.isEmbedding.isSimplyConnected_image]
  have : ContractibleSpace (univ : Set ℂ) := (Homeomorph.Set.univ ℂ).contractibleSpace
  exact SimplyConnectedSpace.ofContractible _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E}
  {X : Type*} [TopologicalSpace X]

/-- The segment between two points of a convex set, as a path in it. -/
def segmentPath (hR : Convex ℝ R) (a c : R) : Path a c where
  toFun t := ⟨Path.segment (a : E) c t, hR.segment_subset a.2 c.2
    (Path.range_segment (a : E) c ▸ mem_range_self t)⟩
  continuous_toFun := (Path.segment (a : E) c).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment (a : E) c).source
  target' := Subtype.ext (Path.segment (a : E) c).target

variable {b : X} {r₀ : R}

/-- The loop that runs out along a spoke of `σ` and back along a spoke of `τ`. -/
def switchLoop (hR : Convex ℝ R) (σ τ : C(R, X)) (hσ : σ r₀ = b) (hτ : τ r₀ = b) (r r' : R)
    (h : σ r = τ r') : Path b b :=
  (((segmentPath hR r₀ r).map σ.continuous).cast hσ.symm rfl).trans
    ((((segmentPath hR r₀ r').map τ.continuous).cast hτ.symm h).symm)

/-- The class of a switch loop. -/
def switchClass (hR : Convex ℝ R) (σ τ : C(R, X)) (hσ : σ r₀ = b) (hτ : τ r₀ = b) (r r' : R)
    (h : σ r = τ r') : FundamentalGroup.Concat X b :=
  FundamentalGroup.Concat.mk (switchLoop hR σ τ hσ hτ r r' h)

/-- Paths in a convex set with the same ends have homotopic images. -/
theorem homotopic_map_of_convex (hR : Convex ℝ R) (σ : C(R, X)) {a c : R} (p q : Path a c) :
    (p.map σ.continuous).Homotopic (q.map σ.continuous) := by
  have : ContractibleSpace R := hR.contractibleSpace ⟨a, a.2⟩
  have : SimplyConnectedSpace R := SimplyConnectedSpace.ofContractible R
  exact (SimplyConnectedSpace.paths_homotopic p q).map σ

/-- Switch loops at one point compose. -/
theorem switchClass_mul (hR : Convex ℝ R) (σ τ υ : C(R, X)) (hσ : σ r₀ = b) (hτ : τ r₀ = b)
    (hυ : υ r₀ = b) (r r' r'' : R) (h : σ r = τ r') (h' : τ r' = υ r'') :
    switchClass hR σ τ hσ hτ r r' h * switchClass hR τ υ hτ hυ r' r'' h' =
      switchClass hR σ υ hσ hυ r r'' (h.trans h') := by
  unfold switchClass switchLoop
  rw [FundamentalGroup.Concat.mk_mul_mk]
  refine Homeomorph.concatMk_eq_concatMk ?_
  have key : ∀ {x y z : X} (A : Path b x) (B : Path b y) (C : Path b z) (e : x = y) (e' : y = z),
      Path.Homotopic.Quotient.mk ((A.trans (B.cast rfl e).symm).trans
        (B.trans (C.cast rfl e').symm)) =
      Path.Homotopic.Quotient.mk (A.trans (C.cast rfl (e.trans e')).symm) := by
    rintro x y z A B C rfl rfl
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans_trans]
  exact key (((segmentPath hR r₀ r).map σ.continuous).cast hσ.symm rfl)
    (((segmentPath hR r₀ r').map τ.continuous).cast hτ.symm rfl)
    (((segmentPath hR r₀ r'').map υ.continuous).cast hυ.symm rfl) h h'

/-- The switch loop of one map at one point is trivial. -/
theorem switchClass_self (hR : Convex ℝ R) (σ : C(R, X)) (hσ : σ r₀ = b) (r : R) :
    switchClass hR σ σ hσ hσ r r rfl = 1 :=
  mul_eq_left.1 (switchClass_mul hR σ σ σ hσ hσ hσ r r r rfl rfl)

/-- The switch loop of `τ` and `σ` is inverse to that of `σ` and `τ`. -/
theorem switchClass_inv (hR : Convex ℝ R) (σ τ : C(R, X)) (hσ : σ r₀ = b) (hτ : τ r₀ = b)
    (r r' : R) (h : σ r = τ r') :
    (switchClass hR σ τ hσ hτ r r' h)⁻¹ = switchClass hR τ σ hτ hσ r' r h.symm := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [switchClass_mul, switchClass_self]

/-- If two maps agree along the segment from `k` to `r`, their switch loops at `k` and at `r`
are the same. -/
theorem switchClass_eq_of_segment (hR : Convex ℝ R) (σ τ : C(R, X)) (hσ : σ r₀ = b)
    (hτ : τ r₀ = b) (k r : R) (hk : σ k = τ k) (hr : σ r = τ r)
    (h : ∀ s : R, (s : E) ∈ segment ℝ (k : E) r → σ s = τ s) :
    switchClass hR σ τ hσ hτ r r hr = switchClass hR σ τ hσ hτ k k hk := by
  refine Homeomorph.concatMk_eq_concatMk ?_
  have e : ((segmentPath hR k r).map σ.continuous) =
      ((segmentPath hR k r).map τ.continuous).cast hk hr := by
    ext t
    exact h _ (Path.range_segment (k : E) r ▸ mem_range_self t)
  have key : ∀ {x x' y y' : X} (A : Path b x) (A' : Path b x') (q : Path x y) (q' : Path x' y')
      (ex : x = x') (ey : y = y'), q = q'.cast ex ey →
      Path.Homotopic.Quotient.mk ((A.trans q).trans ((A'.trans q').cast rfl ey).symm) =
        Path.Homotopic.Quotient.mk (A.trans (A'.cast rfl ex).symm) := by
    rintro x x' y y' A A' q q' rfl rfl rfl
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm_trans]
  have split : ∀ {p₀ x y : X} (e₀ : b = p₀) (P : Path p₀ x) (Q : Path p₀ y) (S : Path x y),
      Q.Homotopic (P.trans S) → Path.Homotopic.Quotient.mk (Q.cast e₀ rfl) =
        Path.Homotopic.Quotient.mk ((P.cast e₀ rfl).trans S) := by
    rintro p₀ x y rfl P Q S hQ
    exact Quotient.sound hQ
  have hhom : ∀ υ : C(R, X), ((segmentPath hR r₀ r).map υ.continuous).Homotopic
      (((segmentPath hR r₀ k).map υ.continuous).trans
        ((segmentPath hR k r).map υ.continuous)) := fun υ => by
    rw [← Path.map_trans]
    exact homotopic_map_of_convex hR υ _ _
  have hswitch : ∀ {x y : X} (P P' : Path b x) (Q Q' : Path b y) (e : x = y),
      Path.Homotopic.Quotient.mk P = Path.Homotopic.Quotient.mk P' →
      Path.Homotopic.Quotient.mk Q = Path.Homotopic.Quotient.mk Q' →
      Path.Homotopic.Quotient.mk (P.trans (Q.cast rfl e).symm) =
        Path.Homotopic.Quotient.mk (P'.trans (Q'.cast rfl e).symm) := by
    rintro x y P P' Q Q' rfl hP hQ
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hP, hQ]
  exact (hswitch _ _ _ _ hr (split hσ.symm _ _ _ (hhom σ))
    (split hτ.symm _ _ _ (hhom τ))).trans (key _ _ _ _ hk hr e)

/-- If one map is constant along the segment from `r` to `r'`, its switch loop between the two
points is trivial. -/
theorem switchClass_eq_one_of_segment (hR : Convex ℝ R) (σ : C(R, X)) (hσ : σ r₀ = b) (r r' : R)
    (h : σ r = σ r') (hc : ∀ s : R, (s : E) ∈ segment ℝ (r : E) r' → σ s = σ r) :
    switchClass hR σ σ hσ hσ r r' h = 1 := by
  rw [← switchClass_self hR σ hσ r]
  refine Homeomorph.concatMk_eq_concatMk ?_
  have e : (segmentPath hR r r').map σ.continuous = (Path.refl (σ r)).cast rfl h.symm := by
    ext t
    exact hc _ (Path.range_segment (r : E) r' ▸ mem_range_self t)
  have key : ∀ {p₀ x y : X} (e₀ : b = p₀) (P : Path p₀ x) (Q : Path p₀ y) (h : x = y),
      Q.Homotopic (P.trans ((Path.refl x).cast rfl h.symm)) →
      Path.Homotopic.Quotient.mk ((P.cast e₀ rfl).trans (Q.cast e₀ h).symm) =
        Path.Homotopic.Quotient.mk ((P.cast e₀ rfl).trans (P.cast e₀ rfl).symm) := by
    rintro p₀ x y rfl P Q rfl hQ
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.eq.2 hQ]
  refine key hσ.symm _ _ h ?_
  rw [← e, ← Path.map_trans]
  exact homotopic_map_of_convex hR σ _ _

/-- A map that carries two of the maps to two others carries their switch loops to those of the
others. -/
theorem map_switchClass (hR : Convex ℝ R) (φ : C(X, X)) (hφ : φ b = b) (σ τ σ' τ' : C(R, X))
    (hσ : σ r₀ = b) (hτ : τ r₀ = b) (hσ' : σ' r₀ = b) (hτ' : τ' r₀ = b)
    (eσ : ∀ s, φ (σ s) = σ' s) (eτ : ∀ s, φ (τ s) = τ' s) (r r' : R) (h : σ r = τ r')
    (h' : σ' r = τ' r') :
    FundamentalGroup.Concat.map φ hφ (switchClass hR σ τ hσ hτ r r' h) =
      switchClass hR σ' τ' hσ' hτ' r r' h' := by
  rw [switchClass, Surface.PunctureMarking.concatMap_mk]
  refine congrArg FundamentalGroup.Concat.mk ?_
  ext t
  simp only [switchLoop, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply,
    Path.symm_apply]
  split_ifs
  exacts [eσ _, eτ _]

/-- The switch loop at the common root is trivial. -/
theorem switchClass_root (hR : Convex ℝ R) (σ τ : C(R, X)) (hσ : σ r₀ = b) (hτ : τ r₀ = b) :
    switchClass hR σ τ hσ hτ r₀ r₀ (hσ.trans hτ.symm) = 1 := by
  have hrefl : segmentPath hR r₀ r₀ = Path.refl r₀ := by
    ext t
    simp [segmentPath]
  have key : ∀ {x : X} (e : b = x),
      Path.Homotopic.Quotient.mk (((Path.refl x).cast e rfl).trans
        ((Path.refl x).cast e rfl).symm) = Path.Homotopic.Quotient.mk (Path.refl b) := by
    rintro x rfl
    simp
  refine (Homeomorph.concatMk_eq_concatMk (b := Path.refl b) ?_).trans rfl
  refine Eq.trans ?_ (key hσ.symm)
  refine congrArg Path.Homotopic.Quotient.mk ?_
  ext t
  simp only [switchLoop, hrefl, Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe,
    Path.refl_apply, Function.comp_apply]
  split_ifs <;> simp [hσ, hτ]

/-- **Switch loops generate.**  Finitely many maps of a compact convex set cover a Hausdorff space
with local uniqueness of paths and agree at `r₀`.  A subgroup of the fundamental group that holds
their switch loops is the whole group. -/
theorem eq_top_of_switchClass_mem [T2Space X] {ι : Type*} [Finite ι] (hR : Convex ℝ R)
    (hRc : IsCompact R) (σ : ι → C(R, X)) (hb : ∀ i, σ i r₀ = b)
    (hcov : ∀ x, ∃ i r, σ i r = x)
    (hloc : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ (u v : X) (p q : Path u v),
      (∀ t, p t ∈ W) → (∀ t, q t ∈ W) → p.Homotopic q)
    (H : Subgroup (FundamentalGroup.Concat X b))
    (hH : ∀ i j r r' (h : σ i r = σ j r'),
      switchClass hR (σ i) (σ j) (hb i) (hb j) r r' h ∈ H) : H = ⊤ := by
  classical
  have : CompactSpace R := isCompact_iff_compactSpace.1 hRc
  have hanchor : ∀ x : X, ∃ A : Path b x, ∀ i r (h : σ i r = x),
      FundamentalGroup.Concat.mk ((((segmentPath hR r₀ r).map (σ i).continuous).cast
        (hb i).symm h.symm).trans A.symm) ∈ H := by
    intro x
    obtain ⟨j, r', rfl⟩ := hcov x
    exact ⟨((segmentPath hR r₀ r').map (σ j).continuous).cast (hb j).symm rfl,
      fun i r h => hH i j r r' h⟩
  choose A hA using hanchor
  let cl : ∀ {u v : X}, Path u v → FundamentalGroup.Concat X b :=
    fun {u v} p => FundamentalGroup.Concat.mk ((A u).trans (p.trans (A v).symm))
  have hcl : ∀ {u v : X} {p q : Path u v}, p.Homotopic q → cl p = cl q := by
    intro u v p q h
    refine Homeomorph.concatMk_eq_concatMk ?_
    simp only [Path.Homotopic.Quotient.mk_trans]
    rw [Path.Homotopic.Quotient.eq.2 h]
  have htrans : ∀ {u v w : X} (p : Path u v) (q : Path v w), cl (p.trans q) = cl p * cl q := by
    intro u v w p q
    rw [FundamentalGroup.Concat.mk_mul_mk]
    refine Homeomorph.concatMk_eq_concatMk ?_
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans_trans]
  have hsymm : ∀ {u v : X} (p : Path u v), cl p.symm = (cl p)⁻¹ := by
    intro u v p
    rw [FundamentalGroup.Concat.inv_mk]
    refine Homeomorph.concatMk_eq_concatMk ?_
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
  -- a segment inside one of the maps
  have hpiece : ∀ i (r r' : R) {u v : X} (hu : σ i r = u) (hv : σ i r' = v),
      cl (((segmentPath hR r r').map (σ i).continuous).cast hu.symm hv.symm) ∈ H := by
    rintro i r r' u v rfl rfl
    have h2 := H.mul_mem (H.inv_mem (hA _ i r rfl)) (hA _ i r' rfl)
    rw [FundamentalGroup.Concat.inv_mk, FundamentalGroup.Concat.mk_mul_mk] at h2
    convert h2 using 1
    refine Homeomorph.concatMk_eq_concatMk ?_
    have hseg := Path.Homotopic.Quotient.eq.2 (homotopic_map_of_convex hR (σ i)
      (segmentPath hR r₀ r') ((segmentPath hR r₀ r).trans (segmentPath hR r r')))
    simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans] at hseg
    have key : ∀ {p₀ : X} (e : b = p₀) {x y : X} (P : Path.Homotopic.Quotient p₀ x)
        (Q : Path.Homotopic.Quotient p₀ y) (S : Path.Homotopic.Quotient x y)
        (U : Path.Homotopic.Quotient b x) (V : Path.Homotopic.Quotient b y), Q = P.trans S →
        U.trans (S.trans V.symm) =
          ((P.cast e rfl).trans U.symm).symm.trans ((Q.cast e rfl).trans V.symm) := by
      rintro p₀ rfl x y P Q S U V rfl
      simp [Path.Homotopic.Quotient.symm_trans_eq, Path.Homotopic.Quotient.symm_symm_eq,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans_trans]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_cast]
    simpa using key (hb i).symm _ _ _ _ _ hseg
  -- near every point the segments reach the point inside a set with unique paths
  have hnear : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ (u v : X) (p : Path u v), (∀ t, p t ∈ V) → cl p ∈ H := by
    intro x
    obtain ⟨W, hWo, hxW, hW⟩ := hloc x
    let O : ι → Set R := fun i => {r | ∃ k : R, σ i k = x ∧
      ∀ s : R, (s : E) ∈ segment ℝ (r : E) k → σ i s ∈ W}
    have hO : ∀ i k, σ i k = x → k ∈ interior (O i) := by
      intro i k hk
      have hn : (σ i) ⁻¹' W ∈ 𝓝 k :=
        (hWo.preimage (σ i).continuous).mem_nhds (show σ i k ∈ W by rwa [hk])
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hn
      refine mem_interior.2 ⟨ball k ε, fun r hr => ⟨k, hk, fun s hs => hball ?_⟩, isOpen_ball,
        mem_ball_self hε⟩
      exact ((convex_ball (k : E) ε).segment_subset hr (mem_ball_self hε)) hs
    let V : Set X := W ∩ ⋂ i, (σ i '' (interior (O i))ᶜ)ᶜ
    have hV : IsOpen V := hWo.inter (isOpen_iInter_of_finite fun i =>
      ((isOpen_interior.isClosed_compl.isCompact).image (σ i).continuous).isClosed.isOpen_compl)
    refine ⟨V, hV, ⟨hxW, mem_iInter.2 fun i => ?_⟩, fun u v p hp => ?_⟩
    · rintro ⟨r, hr, hrx⟩
      exact hr (hO i r hrx)
    · have hside : ∀ y ∈ V, ∃ q : Path y x, (∀ t, q t ∈ W) ∧ cl q ∈ H := by
        intro y hy
        obtain ⟨i, r, rfl⟩ := hcov y
        obtain ⟨k, hk, hks⟩ : r ∈ O i := interior_subset (by
          by_contra h
          exact mem_iInter.1 hy.2 i ⟨r, h, rfl⟩)
        exact ⟨((segmentPath hR r k).map (σ i).continuous).cast rfl hk.symm,
          fun t => hks _ (Path.range_segment (r : E) k ▸ mem_range_self t), hpiece i r k rfl hk⟩
      obtain ⟨q₁, hq₁, hq₁'⟩ := hside u (by simpa using hp 0)
      obtain ⟨q₂, hq₂, hq₂'⟩ := hside v (by simpa using hp 1)
      have hmem : ∀ t, q₁.trans q₂.symm t ∈ W := fun t => by
        have ht : q₁.trans q₂.symm t ∈ range (q₁.trans q₂.symm) := mem_range_self t
        rw [Path.trans_range, Path.symm_range] at ht
        rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
        exacts [hs ▸ hq₁ s, hs ▸ hq₂ s]
      rw [hcl (hW u v p _ (fun t => (hp t).1) hmem), htrans, hsymm]
      exact H.mul_mem hq₁' (H.inv_mem hq₂')
  choose V hVo hxV hVH using hnear
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath z.unop)
  obtain rfl : FundamentalGroup.Concat.mk γ = z := by
    rw [FundamentalGroup.Concat.mk, hγ]
    rfl
  obtain ⟨s, hs0, hsm, ⟨n, hn⟩, hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun x => γ ⁻¹' V x) (fun x => (hVo x).preimage γ.continuous)
    (fun t _ => mem_iUnion.2 ⟨γ t, hxV _⟩)
  have key : ∀ m, cl (γ.subpath 0 (s m)) ∈ H := by
    intro m
    induction m with
    | zero =>
      rw [hs0, Path.subpath_self]
      have h1 := htrans (Path.refl (γ 0)) (Path.refl (γ 0))
      rw [hcl (Path.Homotopic.refl_trans (Path.refl (γ 0)))] at h1
      rw [left_eq_mul] at h1
      exact h1 ▸ H.one_mem
    | succ m ih =>
      obtain ⟨x, hx⟩ := hs m
      have hstep := hVH x _ _ (γ.subpath (s m) (s (m + 1))) fun t => by
        have ht : γ.subpath (s m) (s (m + 1)) t ∈ range (γ.subpath (s m) (s (m + 1))) :=
          mem_range_self t
        rw [Path.range_subpath_of_le _ _ _ (hsm (Nat.le_succ m))] at ht
        obtain ⟨w, hw, hw'⟩ := ht
        exact hw' ▸ hx hw
      have hsub : (γ.subpath 0 (s (m + 1))).Homotopic
          ((γ.subpath 0 (s m)).trans (γ.subpath (s m) (s (m + 1)))) :=
        Path.Homotopic.symm ⟨Path.Homotopy.subpathTransSubpath γ 0 (s m) (s (m + 1))⟩
      rw [hcl hsub, htrans]
      exact H.mul_mem ih hstep
  obtain ⟨i, -⟩ := hcov b
  have hAb : FundamentalGroup.Concat.mk (A b) ∈ H := by
    have h0 := H.inv_mem (hA b i r₀ (hb i))
    rw [FundamentalGroup.Concat.inv_mk] at h0
    convert h0 using 1
    refine Homeomorph.concatMk_eq_concatMk ?_
    have hrefl : segmentPath hR r₀ r₀ = Path.refl r₀ := by
      ext t
      simp [segmentPath]
    have hmap : ((Path.refl r₀).map (σ i).continuous).cast (hb i).symm (hb i).symm =
        Path.refl b := by
      ext t
      exact hb i
    rw [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_trans, hrefl, hmap]
    simp [Path.Homotopic.Quotient.symm_symm_eq,
      Path.Homotopic.Quotient.mk_symm]
  have hext : ∀ {u v : X} (hu : u = b) (hv : v = b) (p : Path u v), (∀ t, p t = γ t) →
      cl p ∈ H → FundamentalGroup.Concat.mk γ ∈ H := by
    intro u v hu hv p hp h
    subst hu hv
    obtain rfl : p = γ := Path.ext (funext hp)
    have h2 := H.mul_mem (H.mul_mem (H.inv_mem hAb) h) hAb
    simp only [cl, FundamentalGroup.Concat.inv_mk, FundamentalGroup.Concat.mk_mul_mk] at h2
    convert h2 using 1
    refine Homeomorph.concatMk_eq_concatMk ?_
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans_trans]
  refine hext γ.source ?_ (γ.subpath 0 (s n)) (fun t => ?_) (key n)
  · rw [hn n le_rfl]
    exact γ.target
  · rw [hn n le_rfl]
    simp [Path.subpath]

end QuantisationTheory.HyperellipticKernel

end
