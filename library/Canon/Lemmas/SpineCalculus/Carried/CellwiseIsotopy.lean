/-
Homeomorphisms that keep every cell of a finite cell structure.
-/
import Canon.Lemmas.Topology.BallBoundaryIsotopy
import Canon.Lemmas.Topology.SimplexBall
import Mathlib.Topology.UnitInterval

/-!
# Homeomorphisms that keep every cell

A space covered by finitely many embedded simplices, any two of which meet inside the boundary of
the larger one and each of whose boundaries is covered by smaller ones, is a finite cell complex.
A homeomorphism that maps every cell onto itself is isotopic to the identity through such
homeomorphisms: the isotopy is built cell by cell, each time extended from the boundary by the
Alexander trick.

## Main results

* `SpineCalculus.exists_isotopy_of_forall_cell`: the isotopy.
-/

noncomputable section

open Set Metric
open scoped unitInterval

namespace SpineCalculus

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E]

/-- An isotopy of a ball with boundary values that are only given on the boundary: a continuous
family of bijections of the boundary from the identity to the values of a homeomorphism extends to
an isotopy from the identity to that homeomorphism. -/
theorem exists_isotopy_of_continuousOn_boundary (Θ : X ≃ₜ closedBall (0 : E) 1) (φ : X ≃ₜ X)
    (b : I × X → X) (hc : ContinuousOn b (univ ×ˢ {x | ‖(Θ x : E)‖ = 1}))
    (hb : ∀ s, BijOn (fun x => b (s, x)) {x | ‖(Θ x : E)‖ = 1} {x | ‖(Θ x : E)‖ = 1})
    (h0 : ∀ x, ‖(Θ x : E)‖ = 1 → b (0, x) = x)
    (h1 : ∀ x, ‖(Θ x : E)‖ = 1 → b (1, x) = φ x) :
    ∃ G : C(I × X, X), (∀ x, G (0, x) = x) ∧ (∀ x, G (1, x) = φ x) ∧
      (∀ s, IsHomeomorph fun x => G (s, x)) ∧
      ∀ s x, ‖(Θ x : E)‖ = 1 → G (s, x) = b (s, x) := by
  let ι : sphere (0 : E) 1 → X := fun u => Θ.symm ⟨u, sphere_subset_closedBall u.2⟩
  have hι : ∀ u, ‖(Θ (ι u) : E)‖ = 1 := fun u => by
    simp only [ι, Θ.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 u.2
  have hιc : Continuous ι := Θ.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  let β : I × sphere (0 : E) 1 → sphere (0 : E) 1 := fun p =>
    ⟨Θ (b (p.1, ι p.2)), mem_sphere_zero_iff_norm.2 ((hb p.1).mapsTo (hι p.2))⟩
  have hβ : Continuous β := (continuous_subtype_val.comp (Θ.continuous.comp
    (hc.comp_continuous (continuous_fst.prodMk (hιc.comp continuous_snd))
      fun p => ⟨trivial, hι p.2⟩))).subtype_mk _
  let b' : C(I × X, X) :=
    ⟨fun p => Θ.symm ⟨Homeomorph.SphereCone.cone (fun u => β (p.1, u)) (Θ p.2 : E),
      Homeomorph.SphereCone.cone_mem_closedBall _ (Θ p.2).2⟩,
    Θ.symm.continuous.comp (((Homeomorph.SphereCone.continuous_cone_family hβ).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp
        (Θ.continuous.comp continuous_snd)))).subtype_mk _)⟩
  have hb' : ∀ s x, ‖(Θ x : E)‖ = 1 → b' (s, x) = b (s, x) := by
    intro s x hx
    apply Θ.injective
    apply Subtype.ext
    change (Θ (Θ.symm ⟨Homeomorph.SphereCone.cone (fun u => β (s, u)) (Θ x : E), _⟩) : E) = _
    rw [Θ.apply_symm_apply]
    change Homeomorph.SphereCone.cone (fun u => β (s, u)) (Θ x : E) = _
    rw [Homeomorph.SphereCone.cone_of_norm_eq_one _ hx]
    simp only [β, ι, Θ.symm_apply_apply]
  obtain ⟨G, hG0, hG1, hGh, hGb⟩ := Homeomorph.exists_isotopy_of_boundary_family Θ φ b'
    (fun s => (hb s).congr fun x hx => (hb' s x hx).symm)
    (fun x hx => (hb' 0 x hx).trans (h0 x hx)) fun x hx => (hb' 1 x hx).trans (h1 x hx)
  exact ⟨G, hG0, hG1, hGh, fun s x hx => (hGb s x hx).trans (hb' s x hx)⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- The boundary of the standard simplex: the points with a vanishing coordinate. -/
theorem exists_homeomorph_closedBall_boundary (n : ℕ) :
    ∃ Θ : stdSimplex ℝ (Fin (n + 1)) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ x, ‖(Θ x : EuclideanSpace ℝ (Fin n))‖ = 1 ↔ ∃ a, (x : Fin (n + 1) → ℝ) a = 0 := by
  obtain ⟨φ, hc, hi, hr, hb⟩ := SimplexBall.exists_map_closedBall n
  have : CompactSpace (stdSimplex ℝ (Fin (n + 1))) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  exact ⟨((hc.isClosedEmbedding hi).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr),
    fun x => hb x⟩

/-- A family of bijections of the boundary of an embedded simplex from the identity to a
homeomorphism that keeps the simplex extends to such a family on the simplex. -/
theorem exists_isotopy_extend_cell {n : ℕ} {g : stdSimplex ℝ (Fin (n + 1)) → M}
    (hg : Continuous g) (hinj : Function.Injective g) (h : M ≃ₜ M)
    (hh : h '' range g = range g) (F : I × M → M)
    (hF : ContinuousOn F
      (univ ×ˢ (g '' {x | ∃ a, (x : Fin (n + 1) → ℝ) a = 0})))
    (hb : ∀ s, BijOn (fun p => F (s, p)) (g '' {x | ∃ a, (x : Fin (n + 1) → ℝ) a = 0})
      (g '' {x | ∃ a, (x : Fin (n + 1) → ℝ) a = 0}))
    (h0 : ∀ p ∈ g '' {x | ∃ a, (x : Fin (n + 1) → ℝ) a = 0}, F (0, p) = p)
    (h1 : ∀ p ∈ g '' {x | ∃ a, (x : Fin (n + 1) → ℝ) a = 0}, F (1, p) = h p) :
    ∃ G : I × M → M, ContinuousOn G (univ ×ˢ range g) ∧
      (∀ s, BijOn (fun p => G (s, p)) (range g) (range g)) ∧
      (∀ p ∈ range g, G (0, p) = p) ∧ (∀ p ∈ range g, G (1, p) = h p) ∧
      ∀ s, ∀ p ∈ g '' {x | ∃ a, (x : Fin (n + 1) → ℝ) a = 0}, G (s, p) = F (s, p) := by
  classical
  have : CompactSpace (stdSimplex ℝ (Fin (n + 1))) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_closedBall_boundary n
  set B := {x : stdSimplex ℝ (Fin (n + 1)) | ∃ a, (x : Fin (n + 1) → ℝ) a = 0}
  have hS : {x | ‖(Θ x : EuclideanSpace ℝ (Fin n))‖ = 1} = B := Set.ext hΘ
  let e := (hg.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  have hge : ∀ x, ((e x : range g) : M) = g x := fun _ => rfl
  let φ := (e.trans ((h.image (range g)).trans (Homeomorph.setCongr hh))).trans e.symm
  have hgφ : ∀ x, g (φ x) = h (g x) := fun x => by
    rw [← hge (φ x)]
    simp only [φ, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    rfl
  -- the family on the boundary in the coordinates of the simplex
  let b : I × stdSimplex ℝ (Fin (n + 1)) → stdSimplex ℝ (Fin (n + 1)) := fun p =>
    if hp : F (p.1, g p.2) ∈ range g then e.symm ⟨_, hp⟩ else p.2
  have hgb : ∀ s, ∀ x ∈ B, g (b (s, x)) = F (s, g x) := fun s x hx => by
    have hp : F (s, g x) ∈ range g :=
      image_subset_range g B ((hb s).mapsTo (mem_image_of_mem g hx))
    simp only [b, dif_pos hp]
    rw [← hge, e.apply_symm_apply]
  have hbc : ContinuousOn b (univ ×ˢ B) := by
    refine (hg.isClosedEmbedding hinj).isEmbedding.continuousOn_iff.2 ?_
    have h' : ContinuousOn (fun p : I × stdSimplex ℝ (Fin (n + 1)) => F (p.1, g p.2))
        (univ ×ˢ B) :=
      hF.comp (continuous_fst.prodMk (hg.comp continuous_snd)).continuousOn
        fun p hp => ⟨trivial, mem_image_of_mem g hp.2⟩
    exact h'.congr fun p hp => hgb p.1 p.2 hp.2
  have hbB : ∀ s, BijOn (fun x => b (s, x)) B B := fun s => by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
    · obtain ⟨z, hz, hzx⟩ := (hb s).mapsTo (mem_image_of_mem g hx)
      show b (s, x) ∈ B
      rw [show b (s, x) = z from hinj ((hgb s x hx).trans hzx.symm)]
      exact hz
    · refine hinj ((hb s).injOn (mem_image_of_mem g hx) (mem_image_of_mem g hy) ?_)
      simpa only [hgb s x hx, hgb s y hy] using congrArg g hxy
    · obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := (hb s).surjOn (mem_image_of_mem g hy)
      exact ⟨x, hx, hinj ((hgb s x hx).trans hxy)⟩
  obtain ⟨G, hG0, hG1, hGh, hGb⟩ := exists_isotopy_of_continuousOn_boundary Θ φ b
    (hS.symm ▸ hbc) (fun s => hS.symm ▸ hbB s)
    (fun x hx => hinj <| by
      rw [hgb 0 x ((hΘ x).1 hx), h0 _ (mem_image_of_mem g ((hΘ x).1 hx))])
    (fun x hx => hinj <| by
      rw [hgb 1 x ((hΘ x).1 hx), h1 _ (mem_image_of_mem g ((hΘ x).1 hx)), hgφ])
  let G' : I × M → M := fun p =>
    if hp : p.2 ∈ range g then g (G (p.1, e.symm ⟨_, hp⟩)) else p.2
  have hG' : ∀ s x, G' (s, g x) = g (G (s, x)) := fun s x => by
    simp only [G', dif_pos (mem_range_self x)]
    exact congrArg (fun y => g (G (s, y))) (e.symm_apply_apply x)
  refine ⟨G', ?_, fun s => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (fun p : ↥((univ : Set I) ×ˢ range g) => G' p.1) =
        fun p => g (G (p.1.1, e.symm ⟨p.1.2, p.2.2⟩)) := funext fun p => by
      simp only [G', dif_pos p.2.2]
    change Continuous fun p : ↥((univ : Set I) ×ˢ range g) => G' p.1
    rw [this]
    exact hg.comp (G.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (e.symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _))))
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (hG' s x).symm⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    simp only [hG'] at hxy
    exact congrArg g ((hGh s).injective (hinj hxy))
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := (hGh s).surjective y
    exact ⟨g x, mem_range_self x, (hG' s x).trans (congrArg g hx)⟩
  · rintro _ ⟨x, rfl⟩
    rw [hG', hG0]
  · rintro _ ⟨x, rfl⟩
    rw [hG', hG1, hgφ]
  · rintro s _ ⟨x, hx, rfl⟩
    rw [hG', hGb s x ((hΘ x).2 hx), hgb s x hx]

variable {ι : Type*} [Finite ι]

/-- **Homeomorphisms keeping every cell are isotopic to the identity.** A space is covered by
finitely many embedded simplices, two of which meet inside the boundary of the larger one, and
the boundary of each is covered by smaller ones inside it. A homeomorphism that maps every cell
onto itself is then joined to the identity by homeomorphisms that all do so. -/
theorem exists_isotopy_of_forall_cell (d : ι → ℕ)
    (g : ∀ i, stdSimplex ℝ (Fin (d i + 1)) → M) (hg : ∀ i, Continuous (g i))
    (hinj : ∀ i, Function.Injective (g i)) (hcover : ⋃ i, range (g i) = univ)
    (hbd : ∀ i, ∀ x : stdSimplex ℝ (Fin (d i + 1)), (∃ a, (x : Fin (d i + 1) → ℝ) a = 0) →
      ∃ j, d j < d i ∧ g i x ∈ range (g j) ∧ range (g j) ⊆ range (g i))
    (hinter : ∀ i j, j ≠ i → d j ≤ d i →
      range (g i) ∩ range (g j) ⊆ g i '' {x | ∃ a, (x : Fin (d i + 1) → ℝ) a = 0})
    (h : M ≃ₜ M) (hh : ∀ i, h '' range (g i) = range (g i)) :
    ∃ H : I → M ≃ₜ M, Continuous (fun p : I × M => H p.1 p.2) ∧
      H 0 = Homeomorph.refl M ∧ H 1 = h ∧ ∀ s i, H s '' range (g i) = range (g i) := by
  classical
  have hcpt : ∀ i, IsCompact (range (g i)) := fun i =>
    have : CompactSpace (stdSimplex ℝ (Fin (d i + 1))) :=
      isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
    isCompact_range (hg i)
  set bd : ∀ i, Set M := fun i => g i '' {x | ∃ a, (x : Fin (d i + 1) → ℝ) a = 0} with hbd_def
  let S : ℕ → Set M := fun n => ⋃ i ∈ {i | d i < n}, range (g i)
  have hbdS : ∀ i, bd i ⊆ S (d i) := by
    rintro i _ ⟨x, hx, rfl⟩
    obtain ⟨j, hj, hxj, -⟩ := hbd i x hx
    exact mem_biUnion (show j ∈ {j | d j < d i} from hj) hxj
  have hmeet : ∀ i, range (g i) ∩ S (d i) ⊆ bd i := by
    rintro i p ⟨hp, hpS⟩
    obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 hpS
    exact hinter i j (fun hji => (lt_irrefl (d i)) (hji ▸ hj : d i < d i)) (le_of_lt hj) ⟨hp, hpj⟩
  have key : ∀ n, ∃ F : I × M → M, ContinuousOn F (univ ×ˢ S n) ∧
      (∀ s, InjOn (fun p => F (s, p)) (S n)) ∧
      (∀ s i, d i < n → (fun p => F (s, p)) '' range (g i) = range (g i)) ∧
      (∀ p ∈ S n, F (0, p) = p) ∧ ∀ p ∈ S n, F (1, p) = h p := by
    intro n
    induction n with
    | zero =>
      have hS : S 0 = ∅ := by simp [S]
      exact ⟨fun p => p.2, continuous_snd.continuousOn, fun s p _ q _ hpq => hpq,
        fun s i hi => absurd hi (Nat.not_lt_zero _), by simp [hS], by simp [hS]⟩
    | succ n ih =>
      obtain ⟨F, hFc, hFi, hFr, hF0, hF1⟩ := ih
      -- the boundary of a cell of the next dimension is mapped onto itself
      have hbij : ∀ i, d i = n → ∀ s, BijOn (fun p => F (s, p)) (bd i) (bd i) := by
        intro i hi s
        have hsub : bd i ⊆ S n := hi ▸ hbdS i
        refine ⟨?_, (hFi s).mono hsub, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩
          obtain ⟨j, hj, hxj, hji⟩ := hbd i x hx
          have hm : F (s, g i x) ∈ range (g j) :=
            (hFr s j (hi ▸ hj)).subset (mem_image_of_mem (fun p => F (s, p)) hxj)
          exact hinter i j (fun h => (lt_irrefl (d i)) (h ▸ hj : d i < d i)) hj.le
            ⟨hji hm, hm⟩
        · rintro _ ⟨x, hx, rfl⟩
          obtain ⟨j, hj, hxj, hji⟩ := hbd i x hx
          obtain ⟨q, hq, hqx⟩ := (hFr s j (hi ▸ hj)).symm.subset hxj
          exact ⟨q, hinter i j (fun h => (lt_irrefl (d i)) (h ▸ hj : d i < d i)) hj.le
            ⟨hji hq, hq⟩, hqx⟩
      have hext : ∀ i, d i = n → ∃ G : I × M → M, ContinuousOn G (univ ×ˢ range (g i)) ∧
          (∀ s, BijOn (fun p => G (s, p)) (range (g i)) (range (g i))) ∧
          (∀ p ∈ range (g i), G (0, p) = p) ∧ (∀ p ∈ range (g i), G (1, p) = h p) ∧
          ∀ s, ∀ p ∈ bd i, G (s, p) = F (s, p) := fun i hi => by
        have hsub : bd i ⊆ S n := hi ▸ hbdS i
        exact exists_isotopy_extend_cell (hg i) (hinj i) h (hh i) F
          (hFc.mono (prod_mono subset_rfl hsub)) (hbij i hi) (fun p hp => hF0 p (hsub hp))
          fun p hp => hF1 p (hsub hp)
      choose G hGc hGb hG0 hG1 hGF using hext
      let F' : I × M → M := fun p =>
        if p.2 ∈ S n then F p
        else if hp : ∃ i, d i = n ∧ p.2 ∈ range (g i) then G hp.choose hp.choose_spec.1 p
        else p.2
      have hold : ∀ s, ∀ p ∈ S n, F' (s, p) = F (s, p) := fun s p hp => by
        simp only [F', if_pos hp]
      have hnew : ∀ i (hi : d i = n) s, ∀ p ∈ range (g i), F' (s, p) = G i hi (s, p) := by
        intro i hi s p hp
        by_cases hpS : p ∈ S n
        · rw [hold s p hpS, hGF i hi s p (hmeet i ⟨hp, hi ▸ hpS⟩)]
        · have hex : ∃ i, d i = n ∧ p ∈ range (g i) := ⟨i, hi, hp⟩
          simp only [F', if_neg hpS, dif_pos hex]
          obtain rfl : hex.choose = i := by
            by_contra hne
            exact hpS (hi ▸ hbdS i (hinter i _ hne (by rw [hex.choose_spec.1, hi])
              ⟨hp, hex.choose_spec.2⟩))
          rfl
      have hcases : ∀ p ∈ S (n + 1), p ∈ S n ∨ ∃ i, d i = n ∧ p ∈ range (g i) := by
        intro p hp
        obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 hp
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
        · exact .inl (mem_biUnion (show i ∈ {j | d j < n} from hi') hpi)
        · exact .inr ⟨i, hi', hpi⟩
      -- a point off the smaller cells keeps off them, and stays in its cell
      have hoff : ∀ i (hi : d i = n) s p, p ∈ range (g i) → p ∉ S n →
          F' (s, p) ∈ range (g i) ∧ F' (s, p) ∉ S n ∧
            ∀ j, d j = n → F' (s, p) ∈ range (g j) → j = i := by
        intro i hi s p hp hpS
        have hm : F' (s, p) ∈ range (g i) := hnew i hi s p hp ▸ (hGb i hi s).mapsTo hp
        have hnb : F' (s, p) ∉ bd i := fun hb => by
          obtain ⟨q, hq, hqp⟩ := (hbij i hi s).surjOn hb
          have hq' : q ∈ range (g i) := image_subset_range _ _ hq
          have heq : G i hi (s, q) = G i hi (s, p) := by
            rw [hGF i hi s q hq, ← hnew i hi s p hp]
            exact hqp
          exact hpS (hi ▸ hbdS i ((hGb i hi s).injOn hq' hp heq ▸ hq))
        refine ⟨hm, fun hS => hnb (hmeet i ⟨hm, hi ▸ hS⟩), fun j hj hmj => ?_⟩
        by_contra hne
        exact hnb (hinter i j hne (by omega) ⟨hm, hmj⟩)
      have holdS : ∀ s, ∀ p ∈ S n, F' (s, p) ∈ S n := fun s p hp => by
        obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 hp
        rw [hold s p hp]
        exact mem_biUnion hi ((hFr s i hi).subset (mem_image_of_mem (fun q => F (s, q)) hpi))
      refine ⟨F', ?_, fun s p hp q hq hpq => ?_, fun s i hi => ?_, fun p hp => ?_, fun p hp => ?_⟩
      · have hSn : univ ×ˢ S (n + 1) =
            ⋃ i : {i // d i < n + 1}, (univ : Set I) ×ˢ range (g i.1) := by
          simp only [S, prod_iUnion₂]
          exact
            (iUnion_subtype (fun i => d i < n + 1) fun i => (univ : Set I) ×ˢ range (g i.1)).symm
        rw [hSn]
        refine (locallyFinite_of_finite _).continuousOn_iUnion
          (fun i => isClosed_univ.prod (hcpt i.1).isClosed) fun i => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.1 i.2 with hi | hi
        · refine (hFc.mono (prod_mono subset_rfl fun p hp => mem_biUnion
            (show i.1 ∈ {j | d j < n} from hi) hp)).congr fun p hp => ?_
          exact hold p.1 p.2 (mem_biUnion (show i.1 ∈ {j | d j < n} from hi) hp.2)
        · exact (hGc i.1 hi).congr fun p hp => hnew i.1 hi p.1 p.2 hp.2
      · by_cases hpS : p ∈ S n <;> by_cases hqS : q ∈ S n
        · refine hFi s hpS hqS ?_
          simpa only [hold s p hpS, hold s q hqS] using hpq
        · obtain ⟨i, hi, hqi⟩ := (hcases q hq).resolve_left hqS
          exact absurd ((show F' (s, p) = F' (s, q) from hpq) ▸ holdS s p hpS)
            (hoff i hi s q hqi hqS).2.1
        · obtain ⟨i, hi, hpi⟩ := (hcases p hp).resolve_left hpS
          exact absurd ((show F' (s, q) = F' (s, p) from hpq.symm) ▸ holdS s q hqS)
            (hoff i hi s p hpi hpS).2.1
        · obtain ⟨i, hi, hpi⟩ := (hcases p hp).resolve_left hpS
          obtain ⟨j, hj, hqj⟩ := (hcases q hq).resolve_left hqS
          obtain rfl := (hoff i hi s p hpi hpS).2.2 j hj
            ((show F' (s, q) = F' (s, p) from hpq.symm) ▸ (hoff j hj s q hqj hqS).1)
          refine (hGb j hj s).injOn hpi hqj ?_
          simpa only [hnew j hj s p hpi, hnew j hj s q hqj] using hpq
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
        · exact (image_congr fun p hp => hold s p
            (mem_biUnion (show i ∈ {j | d j < n} from hi') hp)).trans (hFr s i hi')
        · exact (image_congr fun p hp => hnew i hi' s p hp).trans (hGb i hi' s).image_eq
      · rcases hcases p hp with hpS | ⟨i, hi, hpi⟩
        · rw [hold 0 p hpS, hF0 p hpS]
        · rw [hnew i hi 0 p hpi, hG0 i hi p hpi]
      · rcases hcases p hp with hpS | ⟨i, hi, hpi⟩
        · rw [hold 1 p hpS, hF1 p hpS]
        · rw [hnew i hi 1 p hpi, hG1 i hi p hpi]
  obtain ⟨N, hN⟩ := (Set.finite_range d).bddAbove
  obtain ⟨F, hFc, hFi, hFr, hF0, hF1⟩ := key (N + 1)
  have hd : ∀ i, d i < N + 1 := fun i => Nat.lt_succ_of_le (hN (mem_range_self i))
  have hS : S (N + 1) = univ := eq_univ_of_univ_subset (hcover.symm.subset.trans
    (iUnion_subset fun i => subset_biUnion_of_mem (u := fun i => range (g i)) (hd i)))
  have : CompactSpace M := ⟨hcover ▸ isCompact_iUnion hcpt⟩
  rw [hS] at hFc hFi hF0 hF1
  rw [univ_prod_univ, continuousOn_univ] at hFc
  have hsurj : ∀ s, Function.Surjective fun p => F (s, p) := fun s p => by
    obtain ⟨i, hp⟩ := mem_iUnion.1 (hcover.symm.subset (mem_univ p))
    obtain ⟨q, -, hq⟩ := (hFr s i (hd i)).symm.subset hp
    exact ⟨q, hq⟩
  let H : I → M ≃ₜ M := fun s =>
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun p => F (s, p)) ⟨injOn_univ.1 (hFi s), hsurj s⟩)
      (hFc.comp (continuous_const.prodMk continuous_id))
  exact ⟨H, hFc, Homeomorph.ext fun p => hF0 p trivial, Homeomorph.ext fun p => hF1 p trivial,
    fun s i => hFr s i (hd i)⟩

end SpineCalculus

end
