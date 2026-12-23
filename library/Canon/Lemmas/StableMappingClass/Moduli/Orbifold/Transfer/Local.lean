/-
The transfer on the image of a convex piece.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Transfer.Piece
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Mathlib.Analysis.Convex.Contractible

/-!
# The transfer on the image of a piece

Let `q` be an open map whose fibres are the orbits of a finite group acting linearly in a chart
`ι`, and let `B` be a non-empty piece.  The image of `B` is contractible, by the straight homotopy
to a fixed point, and the preimage of the image is the union of the translates of `B`, any two of
which are equal or disjoint.  Hence the cycles of positive degree of the image bound in it, and a
cycle of the preimage whose image bounds has a multiple of its sum of translates which bounds.

## Main results

* `IsPiece.contractibleSpace_image`;
* `IsPiece.liftsCycles`, `IsPiece.detectsBoundaries`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set

universe u

noncomputable section

namespace StableMappingClass.Moduli

/-- The sum of the coefficients of a singular chain. -/
def coefficientSum (X : Type u) [TopologicalSpace X] (k : ℕ) : singularChain X k →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ => 1

/-- The sum of the coefficients is unchanged by a push forward. -/
theorem coefficientSum_singularChainPush {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(Y, X)) (k : ℕ) (c : singularChain Y k) :
    coefficientSum X k (singularChainPush k f c) = coefficientSum Y k c :=
  linearCombination_singularChainPush k f _ c

/-- A boundary of degree `0` has coefficient sum zero. -/
theorem coefficientSum_succBoundary {X : Type u} [TopologicalSpace X] (c : singularChain X 1) :
    coefficientSum X 0 (succBoundary X 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [map_add, hc, hd]
  | single σ a =>
    change coefficientSum X 0 (singularChainBoundary X (0 + 1) (Finsupp.single σ a)) = 0
    rw [singularChainBoundary_single_succ, Fin.sum_univ_two]
    simp [coefficientSum]

/-- A chain of degree `0` with coefficient sum zero carried by a path-connected set is the
boundary of a chain carried by it. -/
theorem exists_succBoundary_eq_of_isPathConnected {X : Type u} [TopologicalSpace X] {S : Set X}
    (hS : IsPathConnected S) {z : singularChain X 0} (hz : z ∈ singularChainsIn X S 0)
    (hsum : coefficientSum X 0 z = 0) :
    ∃ w ∈ singularChainsIn X S 1, succBoundary X 0 w = z := by
  classical
  obtain ⟨b, hb, hjoin⟩ := hS
  have h : ∀ σ ∈ z.support, ∃ τ : singularChain X 1, τ ∈ singularChainsIn X S 1 ∧
      succBoundary X 0 τ = Finsupp.single σ 1 - Finsupp.single (SingularSimplex.vertexAt b) 1 := by
    intro σ hσ
    obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt σ
    have ha : a ∈ S := by
      have := (mem_singularChainsIn_iff z).1 hz _ hσ default
      rwa [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at this
    obtain ⟨γ, hγ⟩ := hjoin ha
    refine ⟨Finsupp.single (SingularSimplex.ofPath γ) 1,
      single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1, ?_⟩
    · rw [SingularSimplex.toMap_ofPath]
      exact hγ _
    · change singularChainBoundary X (0 + 1) _ = _
      rw [singularChainBoundary_single_succ, Fin.sum_univ_two, SingularSimplex.δ_zero_ofPath,
        SingularSimplex.δ_one_ofPath]
      simp [sub_eq_add_neg]
  choose τ hτ hdτ using h
  refine ⟨∑ σ : z.support, z σ.1 • τ σ.1 σ.2,
    Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (hτ σ.1 σ.2), ?_⟩
  have hsum' : ∑ σ ∈ z.support, z σ = 0 := by
    simpa [coefficientSum, Finsupp.linearCombination_apply, Finsupp.sum] using hsum
  simp only [map_sum, map_zsmul, hdτ, smul_sub, Finset.sum_sub_distrib, Finsupp.smul_single_one]
  rw [Finset.sum_coe_sort z.support fun σ => Finsupp.single σ (z σ),
    Finset.sum_coe_sort z.support fun σ => Finsupp.single (SingularSimplex.vertexAt b) (z σ),
    ← Finsupp.single_finsetSum, hsum', Finsupp.single_zero, sub_zero]
  exact Finsupp.sum_single z

/-- A cycle of positive degree carried by a contractible set bounds in it, for a space in any
universe. -/
theorem exists_succBoundary_eq_of_contractibleSpace {X : Type u} [TopologicalSpace X] {S : Set X}
    [ContractibleSpace S] {k : ℕ} {z : singularChain X (k + 1)}
    (hz : z ∈ singularChainsIn X S (k + 1)) (hdz : singularChainBoundary X (k + 1) z = 0) :
    ∃ w ∈ singularChainsIn X S (k + 2), succBoundary X (k + 1) w = z := by
  rw [singularChainsIn_eq_range_singularChainPush] at hz
  obtain ⟨v, rfl⟩ := hz
  set incl : C(S, X) := (ContinuousMap.id X).restrict S
  have hv : singularChainBoundary S (k + 1) v = 0 := by
    refine singularChainPush_injective (k + 1 - 1) (f := incl) Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, hdz, map_zero]
  obtain ⟨b, hb⟩ := exists_boundary_eq_of_subsingleton_homology k
    (subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{u} ℤ))
      (n := k + 1) (by omega) S) hv
  refine ⟨singularChainPush (k + 2) incl b, ⟨b, rfl⟩, ?_⟩
  rw [succBoundary_singularChainPush]
  exact congrArg (singularChainPush (k + 1) incl) hb

variable {G : Type*} [Group G] [Fintype G] {Y X : Type u} {E : Type*} [TopologicalSpace Y]
  [TopologicalSpace X] [MulAction G Y] [ContinuousConstSMul G Y] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {ι : Y → E} {L : G → E →L[ℝ] E}

omit [MulAction G Y] [ContinuousConstSMul G Y] [Fintype G] [Group G] in
/-- A non-empty set with convex image under an open embedding is contractible. -/
theorem contractibleSpace_of_convex_image (hι : Topology.IsOpenEmbedding ι) {B : Set Y}
    (hB : Convex ℝ (ι '' B)) (hne : B.Nonempty) : ContractibleSpace B := by
  have : ContractibleSpace (ι '' B) := hB.contractibleSpace (hne.image ι)
  exact (hι.isEmbedding.homeomorphImage B).contractibleSpace

omit [ContinuousConstSMul G Y] in
/-- The image of a non-empty piece under an open map whose fibres are the orbits is
contractible. -/
theorem IsPiece.contractibleSpace_image (hι : Topology.IsOpenEmbedding ι)
    (hL : ∀ (g : G) y, ι (g • y) = L g (ι y)) {q : C(Y, X)} (hopen : IsOpenMap q)
    (hfib : ∀ a b, q a = q b ↔ ∃ g : G, g • a = b) {B : Set Y} (hB : IsPiece G ι B)
    (hne : B.Nonempty) : ContractibleSpace (q '' B) := by
  obtain ⟨b, hb, hfix⟩ := hB.exists_fixed hι hL hne
  set f : B → q '' B := fun y => ⟨q y, mem_image_of_mem q y.2⟩
  have hf : IsOpenQuotientMap f := by
    refine ⟨?_, (q.continuous.comp continuous_subtype_val).subtype_mk _, fun O hO => ?_⟩
    · rintro ⟨_, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
    · have h : f '' O = Subtype.val ⁻¹' (q '' (Subtype.val '' O)) := by
        ext ⟨x, hx⟩
        constructor
        · rintro ⟨y, hy, hyx⟩
          exact ⟨y, mem_image_of_mem _ hy, congrArg Subtype.val hyx⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
          exact ⟨y, hy, Subtype.ext hyx⟩
      rw [h]
      exact (hopen _ (hB.isOpen.isOpenMap_subtype_val O hO)).preimage continuous_subtype_val
  -- the straight homotopy to the fixed point
  set e : B ≃ₜ ι '' B := hι.isEmbedding.homeomorphImage B
  have he : ∀ y, (e y : E) = ι y := fun y => rfl
  set K : unitInterval × B → B := fun p => e.symm
    ⟨(1 - (p.1 : ℝ)) • ι p.2 + (p.1 : ℝ) • ι b, hB.convex (mem_image_of_mem ι p.2.2)
      (mem_image_of_mem ι hb) (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 _)⟩
  have hK : Continuous K := by
    have : Continuous fun p : unitInterval × B => ι p.2 :=
      hι.continuous.comp (continuous_subtype_val.comp continuous_snd)
    exact e.symm.continuous.comp (((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).smul this).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const) |>.subtype_mk _)
  have hιK : ∀ p, ι (K p) = (1 - (p.1 : ℝ)) • ι p.2 + (p.1 : ℝ) • ι b := fun p => by
    rw [← he, e.apply_symm_apply]
  set g : unitInterval × q '' B → B := fun p => K (p.1, Function.surjInv hf.surjective p.2)
  have hwell : ∀ t y, f (g (t, f y)) = f (K (t, y)) := by
    intro t y
    refine Subtype.ext ((hfib _ _).2 ?_)
    set y' : B := Function.surjInv hf.surjective (f y) with hy'
    have hfy : f y' = f y := Function.surjInv_eq hf.surjective (f y)
    obtain ⟨k, hk⟩ := (hfib (y' : Y) y).1 (congrArg Subtype.val hfy)
    refine ⟨k, hι.injective ?_⟩
    rw [hL, hιK, hιK, map_add, map_smul, map_smul, ← hL, ← hL, hk,
      hfix k _ y'.2 (by rw [hk]; exact y.2)]
  have hg : Continuous fun p => f (g p) := by
    rw [← (IsOpenQuotientMap.id.prodMap hf).isQuotientMap.continuous_iff.symm]
    exact (hf.continuous.comp hK).congr fun p => (hwell p.1 p.2).symm
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨f ⟨b, hb⟩, ⟨{ toFun := fun p => f (g p)
                        continuous_toFun := hg
                        map_zero_left := fun x => ?_
                        map_one_left := fun x => ?_ }⟩⟩
  · obtain ⟨y, rfl⟩ := hf.surjective x
    refine (hwell 0 y).trans (congrArg f ?_)
    exact Subtype.ext (hι.injective (by simp [hιK]))
  · obtain ⟨y, rfl⟩ := hf.surjective x
    refine (hwell 1 y).trans (congrArg f ?_)
    exact Subtype.ext (hι.injective (by simp [hιK]))

omit [ContinuousConstSMul G Y] in
/-- **Cycles of positive degree lift to a piece**: they bound in its image. -/
theorem IsPiece.liftsCycles (hι : Topology.IsOpenEmbedding ι)
    (hL : ∀ (g : G) y, ι (g • y) = L g (ι y)) {q : C(Y, X)} (hopen : IsOpenMap q)
    (hfib : ∀ a b, q a = q b ↔ ∃ g : G, g • a = b) {B : Set Y} (hB : IsPiece G ι B)
    (hne : B.Nonempty) (k : ℕ) : LiftsCycles q (q '' B) (k + 1) := by
  intro z hz hdz
  have := hB.contractibleSpace_image hι hL hopen hfib hne
  obtain ⟨w, hw, hdw⟩ := exists_succBoundary_eq_of_contractibleSpace hz hdz
  exact ⟨1, one_ne_zero, 0, Submodule.zero_mem _, map_zero _, w, hw,
    by rw [one_smul, map_zero, zero_add]; exact hdw.symm⟩

/-- A chain carried by the preimage of the image of a piece has the same sum of translates as a
chain carried by the piece. -/
theorem IsPiece.exists_transferSum_eq {q : C(Y, X)}
    (hfib : ∀ a b, q a = q b ↔ ∃ g : G, g • a = b) {B : Set Y} (hB : IsPiece G ι B) {n : ℕ}
    {c : singularChain Y n} (hc : c ∈ singularChainsIn Y (q ⁻¹' (q '' B)) n) :
    ∃ c₀ ∈ singularChainsIn Y B n, transferSum G n c₀ = transferSum G n c := by
  classical
  have hshift : ∀ (g : G) (x : singularChain Y n),
      transferSum G n (singularChainPush n (translateMap G g) x) = transferSum G n x := by
    intro g x
    simp only [transferSum_apply, ← singularChainPush_comp]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun k => ?_
    congr 2
    ext y
    exact (mul_smul k g y).symm
  -- a simplex lies in one translate of the piece
  have hone : ∀ σ ∈ c.support, ∃ g : G, ∀ t, g • SingularSimplex.toMap σ t ∈ B := by
    intro σ hσ
    set γ := SingularSimplex.toMap σ
    have hcov : ∀ t, ∃ g : G, g • γ t ∈ B := fun t => by
      obtain ⟨y, hy, hyt⟩ := (mem_singularChainsIn_iff c).1 hc σ hσ t
      obtain ⟨g, hgy⟩ := (hfib _ _).1 hyt
      refine ⟨g⁻¹, ?_⟩
      change g⁻¹ • SingularSimplex.toMap σ t ∈ B
      rw [← hgy, inv_smul_smul]
      exact hy
    obtain ⟨g, hg⟩ := hcov (stdSimplex.vertex 0)
    refine ⟨g, fun t => ?_⟩
    set A : Set (stdSimplex ℝ (Fin (n + 1))) := {t | g • γ t ∈ B}
    have hopenA : ∀ k : G, IsOpen {t | k • γ t ∈ B} := fun k =>
      hB.isOpen.preimage ((continuous_const_smul k).comp γ.continuous)
    have hA : IsClopen A := by
      refine ⟨isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun s hs => ?_), hopenA g⟩
      obtain ⟨k, hk⟩ := hcov s
      refine ⟨_, fun u hu hu' => hs ?_, hopenA k, hk⟩
      have := hB.smul_mem (g * k⁻¹) (k • γ u) hu (by rwa [mul_smul, inv_smul_smul])
      have hs' := this (k • γ s) hk
      rwa [mul_smul, inv_smul_smul] at hs'
    have : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
    exact (hA.eq_univ ⟨_, hg⟩).ge (mem_univ t)
  choose g hg using hone
  refine ⟨∑ σ : c.support, singularChainPush n (translateMap G (g σ.1 σ.2))
    (Finsupp.single σ.1 (c σ.1)), Submodule.sum_mem _ fun σ _ => ?_, ?_⟩
  · rw [singularChainPush_single]
    exact single_mem_singularChainsIn_of_forall_mem _ (fun t => hg σ.1 σ.2 t) _
  · simp only [map_sum, hshift]
    rw [Finset.sum_coe_sort c.support fun σ => transferSum G n (Finsupp.single σ (c σ)), ← map_sum]
    exact congrArg _ (Finsupp.sum_single c)

/-- A chain carried by a piece whose sum of translates vanishes has a vanishing sum of translates
by the elements preserving the piece. -/
theorem IsPiece.sum_preservers_push_eq_zero {B : Set Y} (hB : IsPiece G ι B) {n : ℕ}
    {c : singularChain Y n} (hc : c ∈ singularChainsIn Y B n) (hsum : transferSum G n c = 0) :
    ∑ g ∈ preservers G B, singularChainPush n (translateMap G g) c = 0 := by
  classical
  refine eq_zero_of_mem_singularChainsIn_of_disjoint disjoint_compl_right
    (Submodule.sum_mem _ fun g hg => singularChainPush_mem_singularChainsIn n _
      (fun y hy => mem_preservers.1 hg y hy) hc) ?_
  rw [transferSum_apply, ← Finset.sum_add_sum_compl (preservers G B)] at hsum
  rw [eq_neg_of_add_eq_zero_left hsum]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun g hg =>
    singularChainPush_mem_singularChainsIn n (translateMap G g) (T := Bᶜ) (fun y hy hgy =>
      Finset.mem_compl.1 hg (mem_preservers.2 (hB.smul_mem g y hy hgy))) hc)

/-- **The sums of translates detect boundaries on the image of a piece.** -/
theorem IsPiece.detectsBoundaries (hι : Topology.IsOpenEmbedding ι) {q : C(Y, X)}
    (hfib : ∀ a b, q a = q b ↔ ∃ g : G, g • a = b) {B : Set Y} (hB : IsPiece G ι B)
    (hne : B.Nonempty) (k : ℕ) : DetectsBoundaries G q (q '' B) k := by
  classical
  intro z' hz' hdz' c hc hdc
  have hq : ∀ (g : G) y, q (g • y) = q y := fun g y => ((hfib y _).2 ⟨g, rfl⟩).symm
  obtain ⟨y, hy⟩ := hne
  obtain ⟨z₀, hz₀, hS⟩ := hB.exists_transferSum_eq hfib hz'
  set z₁ := ∑ g ∈ preservers G B, singularChainPush k (translateMap G g) z₀ with hz₁def
  have hz₁ : z₁ ∈ singularChainsIn Y B k := Submodule.sum_mem _ fun g hg =>
    singularChainPush_mem_singularChainsIn k _ (fun a ha => mem_preservers.1 hg a ha) hz₀
  set m : ℤ := ((preservers G B).card : ℤ) with hm
  have hm0 : m ≠ 0 := Int.natCast_ne_zero.2 (Finset.card_ne_zero_of_mem (one_mem_preservers B))
  have hS₁ : transferSum G k z₁ = m • transferSum G k z' := by
    have hshift : ∀ g : G, transferSum G k (singularChainPush k (translateMap G g) z₀) =
        transferSum G k z₀ := by
      intro g
      simp only [transferSum_apply, ← singularChainPush_comp]
      refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun j => ?_
      congr 2
      ext a
      exact (mul_smul j g a).symm
    rw [hz₁def, map_sum, Finset.sum_congr rfl fun g _ => hshift g, Finset.sum_const, hS,
      natCast_zsmul]
  have hd₁ : singularChainBoundary Y k z₁ = 0 := by
    rw [hz₁def]
    simp only [map_sum, singularChainBoundary_singularChainPush]
    refine hB.sum_preservers_push_eq_zero (singularChainBoundary_mem_singularChainsIn hz₀) ?_
    rw [← singularChainBoundary_transferSum, hS, singularChainBoundary_transferSum, hdz', map_zero]
  suffices h : ∃ p ∈ singularChainsIn Y B (k + 1), succBoundary Y k p = z₁ by
    obtain ⟨p, hp, hdp⟩ := h
    refine ⟨m, hm0, transferSum G (k + 1) p, transferSum_mem_singularChainsIn G hq
      (singularChainsIn_mono (subset_preimage_image q B) _ hp), ?_⟩
    rw [succBoundary_transferSum, hdp, hS₁]
  cases k with
  | succ j =>
    have := contractibleSpace_of_convex_image hι hB.convex ⟨y, hy⟩
    exact exists_succBoundary_eq_of_contractibleSpace hz₁ hd₁
  | zero =>
    have hpc : IsPathConnected B := by
      rw [isPathConnected_iff_pathConnectedSpace]
      have := contractibleSpace_of_convex_image hι hB.convex ⟨y, hy⟩
      infer_instance
    refine exists_succBoundary_eq_of_isPathConnected hpc hz₁ ?_
    have h0 : coefficientSum Y 0 z' = 0 := by
      rw [← coefficientSum_singularChainPush q, ← hdc, coefficientSum_succBoundary]
    have h1 := congrArg (coefficientSum Y 0) hS₁
    simp only [transferSum_apply, map_sum, map_zsmul, coefficientSum_singularChainPush,
      Finset.sum_const, Finset.card_univ, h0, smul_zero] at h1
    rwa [smul_eq_zero_iff_right Fintype.card_ne_zero] at h1

end StableMappingClass.Moduli
