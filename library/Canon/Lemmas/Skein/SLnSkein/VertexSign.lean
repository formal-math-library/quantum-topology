/-
Change of coefficients and the vertex sign in the stated SL3 skein algebra.
-/
import Canon.Lemmas.Skein.SLnSkein.Coefficients
import Canon.Lemmas.Skein.SLnSkein.VertexCount

/-!
# The sign change `v ↦ -v` of the stated `SL₃` skein algebra

For `n = 3` only the relation at a wall with a vertex has an odd power of `v`; so multiplying a
web by `-1` for each of its vertices carries the stated skein algebra at `v` to that at `-v`.
Relators at a wall are natural in the coefficients, so maps out of the stated algebra follow
homomorphisms of the rings of coefficients.

## Main results

* `Skein.StatedSLnSkein.exists_algHom_of_ringHom`: change of coefficients.
* `Skein.StatedSLnSkein.exists_vertexSign`: the sign change for `n = 3`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {n : ℕ} {o : Manifold.Orientation I S} {R R' : Type*} [CommRing R] [CommRing R']

namespace FramedWeb

omit [FiniteDimensional ℝ E] in
/-- The relators at a wall at the image of the parameter are the images of the relators. -/
theorem wallRelators_map (f : R →+* R') (v : Rˣ) :
    wallRelators (I := I) (S := S) n o (Units.map (f : R →* R') v) =
      Finsupp.mapRange.addMonoidHom f.toAddMonoidHom '' wallRelators n o v := by
  ext x
  have hs : ∀ (V : FramedWeb I S n) (r : R),
      Finsupp.mapRange.addMonoidHom f.toAddMonoidHom (Finsupp.single V r) =
        Finsupp.single V (f r) := fun V r => Finsupp.mapRange_single (f := f) (hf := map_zero f)
  have hu : ∀ u : Rˣ, ((Units.map (f : R →* R') u : R'ˣ) : R') = f u := fun _ => rfl
  have hun : ∀ u : Rˣ, Units.map (f : R →* R') (-u) = -Units.map (f : R →* R') u :=
    fun u => Units.ext (by simp)
  have hc : ∀ k : Fin n, arcConstant n (Units.map (f : R →* R') v) k =
      Units.map (f : R →* R') (arcConstant n v k) := fun k => by
    simp only [arcConstant, map_mul, map_pow, hun]
  simp only [wallRelators, Set.mem_image, Set.mem_union]
  constructor
  · rintro (((⟨b, W₀, W, hW, rfl⟩ | ⟨b, i, j, W, hW, rfl⟩) | ⟨b, W₀, W, hW, rfl⟩) |
      ⟨b, i, j, W, hW, rfl⟩)
    · exact ⟨_, .inl (.inl (.inl ⟨b, W₀, W, hW, rfl⟩)), by
        simp only [map_sub, map_sum, hs, ← hu, map_pow, map_inv, map_mul, map_one, map_neg]⟩
    · exact ⟨_, .inl (.inl (.inr ⟨b, i, j, W, hW, rfl⟩)), by
        simp only [map_sub, hs, hc, map_one, apply_ite f, map_zero, hu]⟩
    · exact ⟨_, .inl (.inr ⟨b, W₀, W, hW, rfl⟩), by
        simp only [map_sub, map_sum, hs, hc, ← map_inv, map_one, hu]⟩
    · exact ⟨_, .inr ⟨b, i, j, W, hW, rfl⟩, by
        simp only [map_sub, hs, apply_ite f, ← hu, map_pow, map_inv, map_mul, map_one, map_zero]⟩
  · rintro ⟨y, ((⟨b, W₀, W, hW, rfl⟩ | ⟨b, i, j, W, hW, rfl⟩) | ⟨b, W₀, W, hW, rfl⟩) |
      ⟨b, i, j, W, hW, rfl⟩, rfl⟩
    · exact .inl (.inl (.inl ⟨b, W₀, W, hW, by
        simp only [map_sub, map_sum, hs, ← hu, map_pow, map_inv, map_mul, map_one, map_neg]⟩))
    · exact .inl (.inl (.inr ⟨b, i, j, W, hW, by
        simp only [map_sub, hs, hc, map_one, apply_ite f, map_zero, hu]⟩))
    · exact .inl (.inr ⟨b, W₀, W, hW, by
        simp only [map_sub, map_sum, hs, hc, ← map_inv, map_one, hu]⟩)
    · exact .inr ⟨b, i, j, W, hW, by
        simp only [map_sub, hs, apply_ite f, ← hu, map_pow, map_inv, map_mul, map_one, map_zero]⟩

end FramedWeb

namespace StatedSLnSkein

/-- A homomorphism on the stated skein algebra followed by a ring homomorphism over `f` gives one
on the stated skein algebra with the coefficients changed along `f`. -/
theorem exists_algHom_of_ringHom (f : R →+* R') (v : Rˣ) {A A' : Type*} [Ring A] [Ring A']
    [Algebra R A] [Algebra R' A'] (T : StatedSLnSkein n o R v →ₐ[R] A) (s : A →+* A')
    (hs : ∀ r, s (algebraMap R A r) = algebraMap R' A' (f r)) :
    ∃ T' : StatedSLnSkein n o R' (Units.map (f : R →* R') v) →ₐ[R'] A',
      ∀ W, T' (mk o R' _ W) = s (T (mk o R v W)) := by
  classical
  let g : FreeAlgebra R' (FramedWeb I S n) →ₐ[R'] A' :=
    FreeAlgebra.lift R' fun W => s (T (mk o R v W))
  have hg : ∀ W, g (FreeAlgebra.ι R' W) = s (T (mk o R v W)) := fun W => by simp [g]
  have key : ∀ x y, statedSLnSkeinRel n o R v x y →
      RingQuot.mkAlgHom R (statedSLnSkeinRel n o R v) x = RingQuot.mkAlgHom R _ y :=
    fun x y h => RingQuot.mkAlgHom_rel R h
  refine ⟨RingQuot.liftAlgHom R' ⟨g, fun {x y} h => ?_⟩, fun W => ?_⟩
  · rcases h with ⟨W, W', hi, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨W₁, W₂, W, hW, rfl, rfl⟩
    · rw [hg, hg]
      exact congrArg s (congrArg T (key _ _ (.inl ⟨W, W', hi, rfl, rfl⟩)))
    · have hmap : (Units.map (f : R →* R') v) ^ 2 = Units.map (f : R →* R') (v ^ 2) :=
        (map_pow _ _ _).symm
      rw [hmap, FramedWeb.interiorRelators_map, FramedWeb.wallRelators_map, ← Set.image_union]
        at hc
      obtain ⟨y, hy, rfl⟩ := hc
      rw [map_zero, show (Finsupp.linearCombination R' (FreeAlgebra.ι R'))
          (Finsupp.mapRange.addMonoidHom f.toAddMonoidHom y) =
          y.sum fun W r => f r • FreeAlgebra.ι R' W by
        rw [Finsupp.linearCombination_apply]
        exact Finsupp.sum_mapRange_index (hf := map_zero _) fun W => zero_smul R' _]
      refine Eq.trans ?_ ((congrArg (fun z => s (T z))
        (key _ _ (.inr (.inl ⟨y, hy, rfl, rfl⟩)))).trans (by simp))
      rw [Finsupp.linearCombination_apply]
      simp only [Finsupp.sum, map_sum, map_smul, hg]
      refine Finset.sum_congr rfl fun W _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def (y W), map_mul, hs]
      rfl
    · rw [hg, map_one]
      exact (congrArg s (congrArg T ((key _ _ (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans
        (map_one _)))).trans (by simp)
    · rw [map_mul, hg, hg, hg]
      refine ((map_mul s _ _).symm.trans ?_)
      refine congrArg s ((map_mul T _ _).symm.trans (congrArg T ?_))
      exact (map_mul _ _ _).symm.trans (key _ _ (.inr (.inr (.inr ⟨W₁, W₂, W, hW, rfl, rfl⟩))))
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply R' g _ _).trans (hg W)

end StatedSLnSkein

namespace FramedWeb

/-- In a move in a ball the numbers of vertices differ as those of the pictures do. -/
theorem IsBallMove.ncard_vertices_add {ι : Type*} {W : ι → FramedWeb I S n}
    {A : ι → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    {V : ι → Set (EuclideanSpace ℝ (Fin 3))} (h : IsBallMove o W A V) (i j : ι) :
    (W i).vertices.ncard + (V j ∩ standardBall).ncard =
      (W j).vertices.ncard + (V i ∩ standardBall).ncard := by
  obtain ⟨φ, ⟨-, -, hinj⟩, hp, ha⟩ := h
  have := (ha i j).ncard_vertices_add
  rwa [(hp i).2.1, (hp j).2.1, (hinj.mono inter_subset_right).ncard_image,
    (hinj.mono inter_subset_right).ncard_image] at this

omit [FiniteDimensional ℝ E] in
/-- In a move at a wall the number of vertices changes by that of the picture, if this has one
vertex at most. -/
theorem IsWallMove.ncard_vertices_add {ι : Type*} {W : ι → FramedWeb I S n}
    {A : ι → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : ι → Set (EuclideanHalfSpace 2 × ℝ)} {T : ι → Fin n → Set (EuclideanHalfSpace 2 × ℝ)}
    (h : IsWallMove o W A V T) (i j : ι) (hi : (V i ∩ standardHalfBall).Subsingleton)
    (hj : V j = ∅) :
    (W i).vertices.ncard = (W j).vertices.ncard + (V i ∩ standardHalfBall).ncard := by
  obtain ⟨ψ, f, -, -, hp, ha, -⟩ := h
  have := (ha i j).ncard_vertices_add
  rw [(hp i).2.1, (hp j).2.1, hj, (hi.injOn _).ncard_image] at this
  simpa using this

end FramedWeb

namespace StatedSLnSkein

open WebPicture FramedWeb

/-- **The sign change for `n = 3`.**  Multiplying every web by `-1` for each of its vertices
carries the stated skein algebra at `v` to that at `-v`. -/
theorem exists_vertexSign [T2Space S] (v : Rˣ) :
    ∃ θ : StatedSLnSkein 3 o R v →ₐ[R] StatedSLnSkein 3 o R (-v),
      ∀ W, θ (mk o R v W) = ((-1 : R) ^ W.vertices.ncard) • mk o R (-v) W := by
  classical
  let g : FreeAlgebra R (FramedWeb I S 3) →ₐ[R] StatedSLnSkein 3 o R (-v) :=
    FreeAlgebra.lift R fun W => ((-1 : R) ^ W.vertices.ncard) • mk o R (-v) W
  have hg : ∀ W, g (FreeAlgebra.ι R W) = ((-1 : R) ^ W.vertices.ncard) • mk o R (-v) W :=
    fun W => by simp [g]
  have key : ∀ x y, statedSLnSkeinRel 3 o R (-v) x y →
      RingQuot.mkAlgHom R (statedSLnSkeinRel 3 o R (-v)) x = RingQuot.mkAlgHom R _ y :=
    fun x y h => RingQuot.mkAlgHom_rel R h
  have hzero : ∀ c ∈ FramedWeb.interiorRelators 3 o (v ^ 2) ∪ FramedWeb.wallRelators 3 o (-v),
      c.sum (fun W r => r • mk o R (-v) W) = 0 := by
    intro c hc
    rw [← neg_sq v] at hc
    refine Eq.trans ?_ ((key _ _ (.inr (.inl ⟨c, hc, rfl, rfl⟩))).trans (map_zero _))
    rw [Finsupp.linearCombination_apply]
    simp only [Finsupp.sum, map_sum, map_smul]
    rfl
  -- a relator at `v` with the signs is a multiple of a relator at `-v`
  have hrel : ∀ c ∈ FramedWeb.interiorRelators 3 o (v ^ 2) ∪ FramedWeb.wallRelators 3 o v,
      ∃ (ε : R) (c' : FramedWeb I S 3 →₀ R),
        c' ∈ FramedWeb.interiorRelators 3 o (v ^ 2) ∪ FramedWeb.wallRelators 3 o (-v) ∧
        c.sum (fun W r => r • ((-1 : R) ^ W.vertices.ncard) • mk o R (-v) W) =
          ε • c'.sum (fun W r => r • mk o R (-v) W) := by
    have hL : ∀ c : FramedWeb I S 3 →₀ R,
        c.sum (fun W r => r • ((-1 : R) ^ W.vertices.ncard) • mk o R (-v) W) =
          Finsupp.linearCombination R
            (fun W => ((-1 : R) ^ W.vertices.ncard) • mk o R (-v) W) c :=
      fun c => (Finsupp.linearCombination_apply R c).symm
    have hL' : ∀ c : FramedWeb I S 3 →₀ R,
        c.sum (fun W r => r • mk o R (-v) W) = Finsupp.linearCombination R (mk o R (-v)) c :=
      fun c => (Finsupp.linearCombination_apply R c).symm
    have hneg : (((-v) : Rˣ) : R) = -(v : R) := Units.val_neg v
    have hv2 : (-v) ^ 2 = v ^ 2 := neg_sq v
    have hv6 : (-v) ^ (2 * 3) = v ^ (2 * 3) := by rw [pow_mul, pow_mul, hv2]
    have hv21 : (-v) ^ (Nat.choose 3 2 * (2 * 3 + 1)) = -(v ^ (Nat.choose 3 2 * (2 * 3 + 1))) :=
      Odd.neg_pow (by decide) v
    have hac : ∀ k : Fin 3, arcConstant 3 (-v) k = arcConstant 3 v k := fun k => by
      simp only [arcConstant, hv6, show (3 - 1 : ℕ) = 2 from rfl, hv2]
    have hball : sinkSourceVertices ∩ standardBall = sinkSourceVertices := by
      refine inter_eq_left.2 ?_
      rintro p (rfl | rfl) <;> intro k <;> fin_cases k <;> norm_num [standardBall]
    have hcard : sinkSourceVertices.ncard = 2 := by
      refine ncard_pair fun h => ?_
      have := congrFun (congrArg WithLp.ofLp h) 0
      norm_num at this
    have hpt : ((halfPoint 1 0, (0 : ℝ)) : EuclideanHalfSpace 2 × ℝ) ∈ standardHalfBall := by
      refine ⟨fun k => ?_, by norm_num, by norm_num⟩
      fin_cases k <;> norm_num [halfPoint, modelWithCornersEuclideanHalfSpace, EuclideanHalfSpace,
        Function.update]
    rintro c ((((⟨W, hW, rfl⟩ | ⟨W, hW, rfl⟩) | ⟨W, hW, rfl⟩) | ⟨W₀, W, hW, rfl⟩) |
      (((⟨b, W₀, W, hW, rfl⟩ | ⟨b, i, j, W, hW, rfl⟩) | ⟨b, W₀, W, hW, rfl⟩) |
        ⟨b, i, j, W, hW, rfl⟩))
    · refine ⟨(-1) ^ (W 0).vertices.ncard, _, .inl (.inl (.inl (.inl ⟨W, hW, rfl⟩))), ?_⟩
      have h1 := hW.ncard_vertices_add 1 0
      have h2 := hW.ncard_vertices_add 2 0
      simp only [empty_inter, ncard_empty, add_zero] at h1 h2
      rw [hL, hL']
      simp only [map_sub, Finsupp.linearCombination_single, h1, h2, smul_sub, smul_smul]
      simp only [mul_comm]
    · refine ⟨(-1) ^ (W 0).vertices.ncard, _, .inl (.inl (.inl (.inr ⟨W, hW, rfl⟩))), ?_⟩
      have h1 := hW.ncard_vertices_add 1 0
      simp only [empty_inter, ncard_empty, add_zero] at h1
      rw [hL, hL']
      simp only [map_sub, Finsupp.linearCombination_single, h1, smul_sub, smul_smul]
      simp only [mul_comm]
    · refine ⟨(-1) ^ (W 0).vertices.ncard, _, .inl (.inl (.inr ⟨W, hW, rfl⟩)), ?_⟩
      have h1 := hW.ncard_vertices_add 1 0
      simp only [empty_inter, ncard_empty, add_zero] at h1
      rw [hL, hL']
      simp only [map_sub, Finsupp.linearCombination_single, h1, smul_sub, smul_smul]
      simp only [mul_comm]
    · refine ⟨(-1) ^ W₀.vertices.ncard, _, .inl (.inr ⟨W₀, W, hW, rfl⟩), ?_⟩
      have h1 : ∀ σ, ((-1 : R)) ^ (W σ).vertices.ncard = (-1) ^ W₀.vertices.ncard := fun σ => by
        have := hW.ncard_vertices_add (some σ) none
        simp only [Option.elim, empty_inter, ncard_empty, add_zero, hball, hcard] at this
        rw [← this, pow_add, neg_one_sq, mul_one]
      rw [hL, hL']
      simp only [map_sub, map_sum, Finsupp.linearCombination_single, h1, smul_sub,
        Finset.smul_sum, smul_smul]
      simp only [mul_comm]
    · refine ⟨(-1) ^ W₀.vertices.ncard, _,
        .inr (.inl (.inl (.inl ⟨b, W₀, W, hW, rfl⟩))), ?_⟩
      have h1 : ∀ σ, ((-1 : R)) ^ W₀.vertices.ncard = -(-1) ^ (W σ).vertices.ncard := fun σ => by
        have hsub := (subsingleton_singleton (a := ((halfPoint 1 0, (0 : ℝ)) :
          EuclideanHalfSpace 2 × ℝ))).anti (inter_subset_left (t := standardHalfBall))
        have := hW.ncard_vertices_add none (some σ) hsub rfl
        simp only [Option.elim] at this
        rw [inter_eq_left.2 (singleton_subset_iff.2 hpt), ncard_singleton] at this
        rw [this, pow_succ, mul_neg_one]
      rw [hL, hL']
      simp only [map_sub, map_sum, Finsupp.linearCombination_single, smul_sub,
        Finset.smul_sum, smul_smul, hv6, hv21, inv_neg, Units.val_neg]
      congr 1
      · rw [mul_comm]
      · refine Finset.sum_congr rfl fun σ _ => ?_
        rw [h1 σ]
        congr 1
        ring
    · refine ⟨(-1) ^ (W 0).vertices.ncard, _,
        .inr (.inl (.inl (.inr ⟨b, i, j, W, hW, rfl⟩))), ?_⟩
      have h1 := hW.ncard_vertices_add 0 1 (by simp) rfl
      simp only [empty_inter, ncard_empty, add_zero] at h1
      rw [hL, hL']
      simp only [map_sub, Finsupp.linearCombination_single, h1, hac, smul_sub, smul_smul]
      simp only [mul_comm]
    · refine ⟨(-1) ^ W₀.vertices.ncard, _, .inr (.inl (.inr ⟨b, W₀, W, hW, rfl⟩)), ?_⟩
      have h1 : ∀ k, (W k).vertices.ncard = W₀.vertices.ncard := fun k => by
        have := hW.ncard_vertices_add none (some k) (by simp) rfl
        simp only [Option.elim, empty_inter, ncard_empty, add_zero] at this
        exact this.symm
      rw [hL, hL']
      simp only [map_sub, map_sum, Finsupp.linearCombination_single, h1, hac, smul_sub,
        Finset.smul_sum, smul_smul]
      simp only [mul_comm]
    · refine ⟨(-1) ^ (W 0).vertices.ncard, _, .inr (.inr ⟨b, i, j, W, hW, rfl⟩), ?_⟩
      have h1 := hW.ncard_vertices_add 0 1 (by simp) rfl
      have h2 := hW.ncard_vertices_add 0 2 (by simp) rfl
      simp only [empty_inter, ncard_empty, add_zero] at h1 h2
      rw [hL, hL']
      simp only [map_sub, Finsupp.linearCombination_single, ← h1, ← h2, hv2, hv6, smul_sub,
        smul_smul]
      simp only [mul_comm]
  refine ⟨RingQuot.liftAlgHom R ⟨g, fun {x y} h => ?_⟩, fun W => ?_⟩
  · rcases h with ⟨W, W', hi, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨W₁, W₂, W, hW, rfl, rfl⟩
    · rw [hg, hg, hi.ncard_vertices_eq (by norm_num)]
      exact congrArg _ (key _ _ (.inl ⟨W, W', hi, rfl, rfl⟩))
    · obtain ⟨ε, c', hc', heq⟩ := hrel c hc
      rw [map_zero, Finsupp.linearCombination_apply]
      simp only [Finsupp.sum, map_sum, map_smul, hg]
      exact heq.trans (by rw [hzero c' hc', smul_zero])
    · rw [hg, map_one, show ((∅ : FramedWeb I S 3).vertices) = ∅ from rfl, ncard_empty, pow_zero,
        one_smul]
      exact (key _ _ (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)
    · rw [map_mul, hg, hg, hg, smul_mul_smul_comm, ← pow_add, ← hW.ncard_vertices_eq (by norm_num)]
      exact congrArg _ ((map_mul _ _ _).symm.trans
        (key _ _ (.inr (.inr (.inr ⟨W₁, W₂, W, hW, rfl, rfl⟩)))))
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply R g _ _).trans (hg W)

end StatedSLnSkein

end Skein
