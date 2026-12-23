import Canon.Other.Proofs.Lemmas.Manifold.PL.RimLabel
import Canon.Other.Proofs.Lemmas.Manifold.PL.Tower

/-!
# The rim of a singular disc as a closed walk of edges

A piecewise-affine singular disc in the space of a complex whose rim, under a map `ρ`, is not
null-homotopic gives a closed walk along edges of a subdivision with non-trivial product of the
labels of `ρ`.
-/

open Set Topology Geometry
open Canon.TriangleSurface

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A walk may be refined step by step, keeping the product of its labels. -/
theorem exists_pathProd_refine {β G : Type*} [Group G] {ℓ ℓ' : β → β → G} {Q : β → β → Prop} :
    ∀ (x : β) (l : List β), (∀ p ∈ (x :: l).zip l, ∃ m : List β,
      (∀ q ∈ (p.1 :: m).zip m, Q q.1 q.2) ∧
      (p.1 :: m).getLast (List.cons_ne_nil _ _) = p.2 ∧ pathProd ℓ' (p.1 :: m) = ℓ p.1 p.2) →
      ∃ m : List β, (∀ q ∈ (x :: m).zip m, Q q.1 q.2) ∧
        (x :: m).getLast (List.cons_ne_nil _ _) = (x :: l).getLast (List.cons_ne_nil _ _) ∧
        pathProd ℓ' (x :: m) = pathProd ℓ (x :: l)
  | x, [], _ => ⟨[], by simp, rfl, by simp [pathProd]⟩
  | x, y :: l, h => by
    obtain ⟨m₁, hQ₁, hlast₁, hp₁⟩ := h (x, y) (by simp)
    obtain ⟨m₂, hQ₂, hlast₂, hp₂⟩ := exists_pathProd_refine (ℓ := ℓ) (ℓ' := ℓ') (Q := Q) y l
      fun p hp ↦ h p (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp)
    dsimp only at hQ₁ hlast₁ hp₁
    obtain ⟨m', hm'⟩ : ∃ m', x :: m₁ = m' ++ [y] :=
      ⟨(x :: m₁).dropLast, by rw [← hlast₁]; exact (List.dropLast_append_getLast _).symm⟩
    refine ⟨m₁ ++ m₂, fun q hq ↦ ?_, ?_, ?_⟩
    · clear hm' m' hp₁ hp₂ hlast₂ h
      induction m₁ generalizing x with
      | nil =>
        obtain rfl : x = y := by simpa using hlast₁
        exact hQ₂ q (by simpa using hq)
      | cons a m₁ ih =>
        rw [List.cons_append, List.zip_cons_cons] at hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hQ₁ (x, a) (by simp)
        · refine ih a (fun q hq ↦ hQ₁ q ?_) (by simpa using hlast₁) hq
          rw [List.zip_cons_cons]
          exact List.mem_cons_of_mem _ hq
    · have : x :: (m₁ ++ m₂) = m' ++ (y :: m₂) := by
        rw [← List.cons_append, hm']; simp
      simp only [this, List.getLast_append_of_ne_nil _ (List.cons_ne_nil y m₂), hlast₂]
      rw [List.getLast_cons (List.cons_ne_nil y l)]
    · rw [← List.cons_append, hm', List.append_assoc, List.singleton_append, pathProd_append,
        ← hm', hp₁, hp₂]
      rfl

/-- A segment which is the union of some of the faces of a complex, its ends being vertices, is
traversed by edges, with the same product for any multiplicative labels. -/
theorem exists_walk_of_segment {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {u v : E}
    (hseg : segment ℝ u v ⊆ K.space)
    (hfull : ∀ s ∈ K.faces, (openFace s ∩ segment ℝ u v).Nonempty →
      (s : Set E) ⊆ segment ℝ u v)
    (hu : {u} ∈ K.faces) (hv : {v} ∈ K.faces) {G : Type*} [Group G] {ℓ : E → E → G}
    (hℓ : ∀ a ∈ segment ℝ u v, ∀ b ∈ segment ℝ u v, ∀ c ∈ segment ℝ u v,
      ℓ a b * ℓ b c = ℓ a c) :
    ∃ m : List E, (∀ q ∈ (u :: m).zip m, (∃ s ∈ K.faces, q.1 ∈ s ∧ q.2 ∈ s) ∧
        q.1 ∈ segment ℝ u v ∧ q.2 ∈ segment ℝ u v) ∧
      (u :: m).getLast (List.cons_ne_nil _ _) = v ∧ pathProd ℓ (u :: m) = ℓ u v := by
  classical
  rcases eq_or_ne u v with rfl | huv
  · have h := hℓ u (left_mem_segment ℝ u u) u (left_mem_segment ℝ u u) u (left_mem_segment ℝ u u)
    exact ⟨[], by simp, rfl, by simpa [pathProd] using (mul_eq_left.1 h).symm⟩
  set P : ℝ →ᵃ[ℝ] E := AffineMap.lineMap u v with hP
  have hPinj : Function.Injective P := AffineMap.lineMap_injective ℝ huv
  have himg : segment ℝ u v = P '' Icc 0 1 := segment_eq_image_lineMap ℝ u v
  let Θ : Set ℝ := {θ | θ ∈ Icc (0 : ℝ) 1 ∧ {P θ} ∈ K.faces}
  have hΘ : Θ.Finite := (hK.preimage fun a _ b _ h ↦
    hPinj (Finset.singleton_injective h)).subset fun θ hθ ↦ hθ.2
  -- consecutive vertices on the segment span a face
  have hnext : ∀ a ∈ Θ, ∀ b ∈ Θ, a < b → (∀ θ ∈ Θ, θ ≤ a ∨ b ≤ θ) →
      ∃ s ∈ K.faces, P a ∈ s ∧ P b ∈ s := by
    intro a ha b hb hab hgap
    have hm : (a + b) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [ha.1.1, hb.1.1], by linarith [ha.1.2, hb.1.2]⟩
    have hmS : P ((a + b) / 2) ∈ segment ℝ u v := himg ▸ mem_image_of_mem P hm
    obtain ⟨s, hs, hms⟩ := exists_face_mem_openFace K (hseg hmS)
    have hsS := hfull s hs ⟨_, hms, hmS⟩
    let A : Set ℝ := P ⁻¹' s
    have hsA : (s : Set E) = P '' A := by
      rw [image_preimage_eq_iff.2]
      exact hsS.trans (himg.subset.trans (image_subset_range P _))
    have hA : ∀ θ ∈ A, θ ∈ Θ := fun θ hθ ↦ by
      obtain ⟨θ', hθ', he⟩ := himg.subset (hsS hθ)
      exact ⟨hPinj he ▸ hθ',
        K.down_closed hs (Finset.singleton_subset_iff.2 hθ) (Finset.singleton_nonempty _)⟩
    have hmA : (a + b) / 2 ∈ convexHull ℝ A := by
      obtain ⟨θ, hθ, he⟩ : P ((a + b) / 2) ∈ P '' convexHull ℝ A := by
        rw [AffineMap.image_convexHull, ← hsA]
        exact openFace_subset_convexHull s hms
      exact hPinj he ▸ hθ
    have hlow : ∃ θ ∈ A, θ ≤ a := by
      by_contra! h
      have : (a + b) / 2 ∈ Ici b := convexHull_min
        (fun θ hθ ↦ (hgap θ (hA θ hθ)).resolve_left (h θ hθ).not_ge) (convex_Ici b) hmA
      rw [mem_Ici] at this
      linarith
    have hhigh : ∃ θ ∈ A, b ≤ θ := by
      by_contra! h
      have : (a + b) / 2 ∈ Iic a := convexHull_min
        (fun θ hθ ↦ (hgap θ (hA θ hθ)).resolve_right (h θ hθ).not_ge) (convex_Iic a) hmA
      rw [mem_Iic] at this
      linarith
    obtain ⟨θ₀, hθ₀, h₀⟩ := hlow
    obtain ⟨θ₁, hθ₁, h₁⟩ := hhigh
    have hmem : ∀ θ ∈ Θ, θ₀ ≤ θ → θ ≤ θ₁ → P θ ∈ s := fun θ hθ hl hr ↦ by
      have hhull : P θ ∈ convexHull ℝ (s : Set E) := by
        rw [hsA, ← AffineMap.image_convexHull]
        exact mem_image_of_mem P (convex_iff_ordConnected.1 (convex_convexHull ℝ A) |>.out
          (subset_convexHull ℝ A hθ₀) (subset_convexHull ℝ A hθ₁) ⟨hl, hr⟩)
      exact Finset.singleton_subset_iff.1 (face_subset_of_mem hθ.2 hs
        (by rw [openFace_singleton]; rfl) hhull)
    exact ⟨s, hs, hmem a ha h₀ (by linarith), hmem b hb (by linarith) h₁⟩
  have h0 : (0 : ℝ) ∈ Θ := ⟨⟨le_rfl, zero_le_one⟩, by simpa [hP] using hu⟩
  have h1 : (1 : ℝ) ∈ Θ := ⟨⟨zero_le_one, le_rfl⟩, by simpa [hP] using hv⟩
  suffices key : ∀ (n : ℕ), ∀ a ∈ Θ, (Θ ∩ Ioi a).ncard ≤ n →
      ∃ m : List E, (∀ q ∈ (P a :: m).zip m, (∃ s ∈ K.faces, q.1 ∈ s ∧ q.2 ∈ s) ∧
          q.1 ∈ segment ℝ u v ∧ q.2 ∈ segment ℝ u v) ∧
        (P a :: m).getLast (List.cons_ne_nil _ _) = v ∧ pathProd ℓ (P a :: m) = ℓ (P a) v by
    simpa [hP] using key _ 0 h0 le_rfl
  intro n
  induction n with
  | zero =>
    intro a ha hn
    have hempty := (ncard_eq_zero (hΘ.subset inter_subset_left)).1 (Nat.le_zero.1 hn)
    obtain rfl : a = 1 := le_antisymm ha.1.2 <| not_lt.1 fun h ↦
      hempty.subset (⟨h1, h⟩ : (1 : ℝ) ∈ Θ ∩ Ioi a)
    have hvv := hℓ v (right_mem_segment ℝ u v) v (right_mem_segment ℝ u v) v
      (right_mem_segment ℝ u v)
    refine ⟨[], by simp, by simp [hP], ?_⟩
    simpa [pathProd, hP] using (mul_eq_left.1 hvv).symm
  | succ n ih =>
    intro a ha hn
    rcases (Θ ∩ Ioi a).eq_empty_or_nonempty with he | hne
    · exact ih a ha (by simp [he])
    obtain ⟨b, hb, hbmin⟩ :=
      exists_min_image (Θ ∩ Ioi a) id (hΘ.subset inter_subset_left) hne
    have hlt : (Θ ∩ Ioi b).ncard < (Θ ∩ Ioi a).ncard := by
      refine ncard_lt_ncard ⟨fun θ hθ ↦ ⟨hθ.1, mem_Ioi.2 (lt_trans (mem_Ioi.1 hb.2) hθ.2)⟩,
        fun h ↦ lt_irrefl b (mem_Ioi.1 (h hb).2)⟩ (hΘ.subset inter_subset_left)
    obtain ⟨m, hm, hlast, hprod⟩ := ih b hb.1 (by omega)
    have hPS : ∀ θ ∈ Θ, P θ ∈ segment ℝ u v := fun θ hθ ↦ himg ▸ mem_image_of_mem P hθ.1
    refine ⟨P b :: m, fun q hq ↦ ?_, by rw [List.getLast_cons (List.cons_ne_nil _ _), hlast], ?_⟩
    · rw [List.zip_cons_cons] at hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨hnext a ha b hb.1 hb.2 fun θ hθ ↦ (le_or_gt θ a).imp id fun h ↦ hbmin θ ⟨hθ, h⟩,
          hPS a ha, hPS b hb.1⟩
      · exact hm q hq
    · rw [pathProd, hprod, hℓ _ (hPS a ha) _ (hPS b hb.1) _ (right_mem_segment ℝ u v)]

variable {Y : Type*} [TopologicalSpace Y] {y₀ : Y}

/-- Where a map is affine along a segment, the label of the segment for the composite is that of
the image segment. -/
theorem rimLabel_comp {S : Set F} {R : Set E} {f : F → E} (ρ : C(R, Y)) (φ : C(S, R))
    (hφ : ∀ w : S, (φ w : E) = f w) {a b : F} (hS : segment ℝ b a ⊆ S) {g : F →ᴬ[ℝ] E}
    (hg : EqOn f g (segment ℝ b a)) :
    rimLabel y₀ (ρ.comp φ) a b = rimLabel y₀ ρ (f a) (f b) := by
  have hgline : ∀ t, g (AffineMap.lineMap b a t) = AffineMap.lineMap (g b) (g a) t := fun t ↦
    (g : F →ᵃ[ℝ] E).apply_lineMap b a t
  have hfab : segment ℝ (f b) (f a) = f '' segment ℝ b a := by
    rw [hg (left_mem_segment ℝ b a), hg (right_mem_segment ℝ b a), hg.image_eq,
      segment_eq_image_lineMap, segment_eq_image_lineMap, image_image]
    simp only [hgline]
  have hR : segment ℝ (f b) (f a) ⊆ R := by
    rw [hfab]
    rintro _ ⟨w, hw, rfl⟩
    exact hφ ⟨w, hS hw⟩ ▸ (φ ⟨w, hS hw⟩).2
  have hpt : ∀ w (hw : w ∈ segment ℝ b a), φ ⟨w, hS hw⟩ = ⟨f w,
    hR (hfab ▸ mem_image_of_mem f hw)⟩ :=
    fun w hw ↦ Subtype.ext (hφ _)
  by_cases hj : Joined y₀ (ρ ⟨f b, hR (left_mem_segment ℝ _ _)⟩)
  · have hj' : Joined y₀ (ρ.comp φ ⟨b, hS (left_mem_segment ℝ b a)⟩) := by
      rwa [ContinuousMap.comp_apply, hpt b (left_mem_segment ℝ b a)]
    have ha : Joined y₀ (ρ ⟨f a, hR (right_mem_segment ℝ _ _)⟩) :=
      hj.trans ⟨(segPath hR).map ρ.continuous⟩
    have ha' : Joined y₀ (ρ.comp φ ⟨a, hS (right_mem_segment ℝ b a)⟩) :=
      hj'.trans ⟨(segPath hS).map (ρ.comp φ).continuous⟩
    rw [rimLabel_of_subset (ρ.comp φ) hS hj' ha', rimLabel_of_subset ρ hR hj ha]
    have hb₁ : ρ.comp φ ⟨b, hS (left_mem_segment ℝ b a)⟩ =
        ρ ⟨f b, hR (left_mem_segment ℝ _ _)⟩ := by
      rw [ContinuousMap.comp_apply, hpt b (left_mem_segment ℝ b a)]
    have ha₁ : ρ.comp φ ⟨a, hS (right_mem_segment ℝ b a)⟩ =
        ρ ⟨f a, hR (right_mem_segment ℝ _ _)⟩ := by
      rw [ContinuousMap.comp_apply, hpt a (right_mem_segment ℝ b a)]
    have key : ∀ {p q p' q' : Y} (hp : Joined y₀ p) (hq : Joined y₀ q) (hp' : Joined y₀ p')
        (hq' : Joined y₀ q') (A : Path p q) (B : Path p' q'), p = p' → q = q' →
        (∀ t, A t = B t) → loopAt hp hq (Path.Homotopic.Quotient.mk A) =
          loopAt hp' hq' (Path.Homotopic.Quotient.mk B) := by
      intro p q p' q' hp hq hp' hq' A B h1 h2 h3
      subst h1 h2
      rw [show A = B from Path.ext (funext h3)]
    refine key _ _ _ _ _ _ hb₁ ha₁ fun t ↦ ?_
    have hseg : (Path.segment b a t : F) ∈ segment ℝ b a :=
      Path.range_segment b a ▸ mem_range_self t
    show ρ (φ ⟨Path.segment b a t, hS hseg⟩) = ρ _
    rw [hpt _ hseg]
    refine congrArg ρ (Subtype.ext ?_)
    show f (Path.segment b a t) = Path.segment (f b) (f a) t
    simp only [Path.segment_apply] at hseg ⊢
    rw [hg hseg, hgline, hg (left_mem_segment ℝ b a), hg (right_mem_segment ℝ b a)]
  · have hj' : ¬ Joined y₀ (ρ.comp φ ⟨b, hS (left_mem_segment ℝ b a)⟩) := by
      rwa [ContinuousMap.comp_apply, hpt b (left_mem_segment ℝ b a)]
    rw [rimLabel, dif_neg fun h ↦ hj' h.2, rimLabel, dif_neg fun h ↦ hj h.2]

/-- The corners of the square, in cyclic order. -/
def squareCorners : List (Fin 2 → ℝ) :=
  [![1, 1], ![-1, 1], ![-1, -1], ![1, -1]]

/-- The sides between successive corners form the sphere, two of them meeting only in common
ends. -/
theorem squareCorners_spec :
    squareCorners.Nodup ∧ (⋃ p ∈ cyclicPairs squareCorners, segment ℝ p.1 p.2) = plSphere 1 ∧
      ∀ p ∈ cyclicPairs squareCorners, ∀ q ∈ cyclicPairs squareCorners, p ≠ q →
        segment ℝ p.1 p.2 ∩ segment ℝ q.1 q.2 ⊆
          ({p.1, p.2} ∩ {q.1, q.2} : Set (Fin 2 → ℝ)) := by
  have hpairs : cyclicPairs squareCorners = [(![1, 1], ![-1, 1]), (![-1, 1], ![-1, -1]),
      (![-1, -1], ![1, -1]), (![1, -1], ![1, 1])] := rfl
  -- each side is the part of the sphere on a line
  have h₀ : ∀ c : ℝ, ∀ x : Fin 2 → ℝ, x ∈ segment ℝ ![1, c] ![-1, c] ↔ x 1 = c ∧ |x 0| ≤ 1 := by
    intro c x
    rw [abs_le, segment_eq_image]
    constructor
    · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
      simp
      constructor <;> [ring; constructor <;> linarith]
    · rintro ⟨h, h1, h2⟩
      refine ⟨(1 - x 0) / 2, ⟨by linarith, by linarith⟩, funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
      · simp; ring
      · simp [h]; ring
  have h₁ : ∀ c : ℝ, ∀ x : Fin 2 → ℝ, x ∈ segment ℝ ![c, 1] ![c, -1] ↔ x 0 = c ∧ |x 1| ≤ 1 := by
    intro c x
    rw [abs_le, segment_eq_image]
    constructor
    · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
      simp
      constructor <;> [ring; constructor <;> linarith]
    · rintro ⟨h, h1, h2⟩
      refine ⟨(1 - x 1) / 2, ⟨by linarith, by linarith⟩, funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
      · simp [h]; ring
      · simp; ring
  have hside : ∀ x : Fin 2 → ℝ,
      (x ∈ segment ℝ ![1, 1] ![-1, 1] ↔ x 1 = 1 ∧ |x 0| ≤ 1) ∧
      (x ∈ segment ℝ ![-1, 1] ![-1, -1] ↔ x 0 = -1 ∧ |x 1| ≤ 1) ∧
      (x ∈ segment ℝ ![-1, -1] ![1, -1] ↔ x 1 = -1 ∧ |x 0| ≤ 1) ∧
      (x ∈ segment ℝ ![1, -1] ![1, 1] ↔ x 0 = 1 ∧ |x 1| ≤ 1) := fun x ↦
    ⟨h₀ 1 x, h₁ (-1) x, segment_symm ℝ (![1, -1] : Fin 2 → ℝ) ![-1, -1] ▸ h₀ (-1) x,
      segment_symm ℝ (![1, 1] : Fin 2 → ℝ) ![1, -1] ▸ h₁ 1 x⟩
  refine ⟨?_, ?_, ?_⟩
  · norm_num [squareCorners, funext_iff, Fin.forall_fin_two]
  · ext x
    obtain ⟨e₁, e₂, e₃, e₄⟩ := hside x
    have hsph : x ∈ plSphere 1 ↔ (|x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧ (|x 0| = 1 ∨ |x 1| = 1) :=
      ⟨fun h ↦ ⟨⟨h.1 0, h.1 1⟩, Fin.exists_fin_two.1 h.2⟩,
        fun h ↦ ⟨Fin.forall_fin_two.2 h.1, Fin.exists_fin_two.2 h.2⟩⟩
    simp only [hpairs, List.mem_cons, List.not_mem_nil, or_false, mem_iUnion, exists_prop,
      or_and_right, exists_or, exists_eq_left, e₁, e₂, e₃, e₄, hsph, abs_eq zero_le_one]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩) <;> simp [h, h']
    · rintro ⟨⟨h0, h1⟩, (h | h) | h | h⟩ <;> simp [h, h0, h1]
  · intro p hp q hq hne x ⟨hxp, hxq⟩
    obtain ⟨e₁, e₂, e₃, e₄⟩ := hside x
    simp only [hpairs, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      simp only [ne_eq, not_true_eq_false] at hne <;>
      simp only [e₁, e₂, e₃, e₄] at hxp hxq <;>
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, funext_iff,
        Fin.forall_fin_two, hxp.1, hxq.1] <;>
      norm_num <;> linarith [hxp.1, hxq.1]

/-- A point of a full subcomplex made of one point is a vertex. -/
theorem singleton_mem_faces_of_full {K : SimplicialComplex ℝ E} {S : Set (Finset E)}
    (h : ∀ T ⊆ S, ∀ s ∈ K.faces, (↑s ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set E) ∨
        (openFace s ∩ ⋃ t ∈ T, convexHull ℝ (t : Set E)).Nonempty) →
      convexHull ℝ (s : Set E) ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set E))
    {x : E} (hx : x ∈ K.space) (hxS : {x} ∈ S) : {x} ∈ K.faces := by
  classical
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx
  have hsub := h {{x}} (singleton_subset_iff.2 hxS) s hs (.inr ⟨x, hxs, by simp⟩)
  simp only [mem_singleton_iff, iUnion_iUnion_eq_left, Finset.coe_singleton,
    convexHull_singleton] at hsub
  rwa [← Finset.Nonempty.subset_singleton_iff (SimplicialComplex.nonempty_of_mem_faces hs) |>.1
    fun y hy ↦ Finset.mem_singleton.2 (hsub (subset_convexHull ℝ _ hy))]

/-- A face which meets a segment that is a full subcomplex has its vertices on it. -/
theorem subset_segment_of_full [DecidableEq E] {K : SimplicialComplex ℝ E} {S : Set (Finset E)}
    (h : ∀ T ⊆ S, ∀ s ∈ K.faces, (↑s ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set E) ∨
        (openFace s ∩ ⋃ t ∈ T, convexHull ℝ (t : Set E)).Nonempty) →
      convexHull ℝ (s : Set E) ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set E))
    {a b : E} (hab : {a, b} ∈ S) : ∀ s ∈ K.faces, (openFace s ∩ segment ℝ a b).Nonempty →
      (s : Set E) ⊆ segment ℝ a b := by
  intro s hs hne
  have hsub := h {{a, b}} (singleton_subset_iff.2 hab) s hs
  simp only [mem_singleton_iff, iUnion_iUnion_eq_left, Finset.coe_insert, Finset.coe_singleton,
    convexHull_pair] at hsub
  exact (subset_convexHull ℝ _).trans (hsub (.inr hne))

/-- The steps of a closed walk are the cyclic pairs of its vertices. -/
theorem zip_closed {β : Type*} (x : β) (l : List β) :
    (x :: (l ++ [x])).zip (l ++ [x]) = cyclicPairs (x :: l) := by
  have h : ∀ (a z : β) (l : List β),
      (a :: (l ++ [z])).zip (l ++ [z]) = (a :: l).zip (l ++ [z]) := by
    intro a z l
    induction l generalizing a with
    | nil => rfl
    | cons b l ih => simp only [List.cons_append, List.zip_cons_cons, ih b]
  rw [h, cyclicPairs, List.rotate_cons_succ, List.rotate_zero]

/-- The rim of a singular disc which is not null-homotopic under `ρ` gives a closed walk along
edges of a subdivision whose product of labels is non-trivial. -/
theorem exists_walk_of_rim [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) {f : (Fin 2 → ℝ) → E} (hf : IsPiecewiseAffineOn f (plBall 2))
    (hfm : MapsTo f (plBall 2) K.space) {R : Set E} (ρ : C(R, Y))
    (hrim : ∀ w : plSphere 1, f w ∈ R)
    (hne : ∀ δ : C(plSphere 1, Y), (∀ w, δ w = ρ ⟨f w, hrim w⟩) → ¬ δ.Nullhomotopic) :
    ∃ (K' : SimplicialComplex ℝ E) (y₀ : Y) (l : List E), K'.faces.Finite ∧ IsSubdivision K' K ∧
      (∀ p ∈ cyclicPairs l,
        (∃ s ∈ K'.faces, p.1 ∈ s ∧ p.2 ∈ s) ∧ segment ℝ p.1 p.2 ⊆ R) ∧
      rimProd (rimLabel y₀ ρ) l ≠ 1 := by
  classical
  obtain ⟨hnd, hunion, hsimple⟩ := squareCorners_spec
  have hside : ∀ p ∈ cyclicPairs squareCorners, segment ℝ p.1 p.2 ⊆ plSphere 1 := fun p hp ↦
    hunion ▸ subset_iUnion₂ (s := fun p _ ↦ segment ℝ p.1 p.2) p hp
  let φ : C(plSphere 1, R) := ⟨fun w ↦ ⟨f w, hrim w⟩,
    (continuousOn_iff_continuous_domRestrict.1 (hf.1.mono fun w hw ↦ hw.1)).subtype_mk _⟩
  have hc₀ : (![1, 1] : Fin 2 → ℝ) ∈ plSphere 1 :=
    hside (![1, 1], ![-1, 1]) (by simp [squareCorners, cyclicPairs]) (left_mem_segment ℝ _ _)
  let y₀ : Y := ρ.comp φ ⟨![1, 1], hc₀⟩
  -- the four sides have non-trivial product
  have hprod : rimProd (rimLabel y₀ (ρ.comp φ)) squareCorners ≠ 1 := by
    refine (rimProd_ne_one_iff_isEssential (ρ.comp φ) (l := [![-1, 1], ![-1, -1], ![1, -1]]) hnd
      (by simp)
      hside hsimple hc₀ (.refl y₀)).2 ⟨hunion.subset, fun hnull ↦
        hne (ρ.comp φ) (fun w ↦ rfl) ?_⟩
    convert hnull.comp_left (⟨Set.inclusion hunion.superset,
      continuous_inclusion hunion.superset⟩ : C(plSphere 1, _)) using 1
    ext w
    rfl
  -- a triangulation of the square with the sides in its one-skeleton and `f` affine on faces
  obtain ⟨T₀, hT₀, hT₀space, hT₀aff⟩ := exists_complex_affineOn hf
  let SC : Set (Finset (Fin 2 → ℝ)) := ⋃ p ∈ cyclicPairs squareCorners,
    {{p.1, p.2}, {p.1}, {p.2}}
  obtain ⟨T, hT, hTsub, -, hTfull⟩ := exists_subdivision hT₀ ∅
    (S := SC) ((List.finite_toSet _).biUnion fun p _ ↦ Set.toFinite _)
  have hTspace : T.space = plBall 2 := hTsub.space_eq.trans hT₀space
  have hSC : ∀ p ∈ cyclicPairs squareCorners,
      {p.1, p.2} ∈ SC ∧ {p.1} ∈ SC ∧ {p.2} ∈ SC := fun p hp ↦
    ⟨mem_biUnion hp (by simp), mem_biUnion hp (by simp), mem_biUnion hp (by simp)⟩
  have hstep : ∀ p ∈ cyclicPairs squareCorners, ∃ m : List (Fin 2 → ℝ),
      (∀ q ∈ (p.1 :: m).zip m,
        (∃ s ∈ T.faces, q.1 ∈ s ∧ q.2 ∈ s) ∧ segment ℝ q.1 q.2 ⊆ plSphere 1) ∧
      (p.1 :: m).getLast (List.cons_ne_nil _ _) = p.2 ∧
      pathProd (rimLabel y₀ (ρ.comp φ)) (p.1 :: m) = rimLabel y₀ (ρ.comp φ) p.1 p.2 := by
    intro p hp
    obtain ⟨h₂, h₁, h₁'⟩ := hSC p hp
    have hball : segment ℝ p.1 p.2 ⊆ T.space := fun x hx ↦ hTspace.symm ▸ (hside p hp hx).1
    obtain ⟨m, hm, hlast, hmp⟩ := exists_walk_of_segment hT hball (subset_segment_of_full hTfull h₂)
      (singleton_mem_faces_of_full hTfull (hball (left_mem_segment ℝ _ _)) h₁)
      (singleton_mem_faces_of_full hTfull (hball (right_mem_segment ℝ _ _)) h₁')
      (ℓ := rimLabel y₀ (ρ.comp φ)) fun a ha b hb c hc ↦ rimLabel_mul (ρ.comp φ)
        (convex_segment _ _) (hside p hp) ha hb hc
    exact ⟨m, fun q hq ↦ ⟨(hm q hq).1, ((convex_segment _ _).segment_subset (hm q hq).2.1
      (hm q hq).2.2).trans (hside p hp)⟩, hlast, hmp⟩
  obtain ⟨m, hm, hmlast, hmprod⟩ := exists_pathProd_refine (ℓ := rimLabel y₀ (ρ.comp φ))
    (ℓ' := rimLabel y₀ (ρ.comp φ))
    (Q := fun a b ↦ (∃ s ∈ T.faces, a ∈ s ∧ b ∈ s) ∧ segment ℝ a b ⊆ plSphere 1)
    ![1, 1] ([![-1, 1], ![-1, -1], ![1, -1]] ++ [![1, 1]])
    fun p hp ↦ hstep p ((congrArg (p ∈ ·) (zip_closed _ _)).mp hp)
  rw [← List.cons_append, ← rimProd_cons] at hmprod
  -- the images of the steps
  have haff : ∀ q ∈ (![1, 1] :: m).zip m, ∃ g : (Fin 2 → ℝ) →ᴬ[ℝ] E,
      EqOn f g (segment ℝ q.1 q.2) := fun q hq ↦ by
    obtain ⟨s, hs, h1, h2⟩ := (hm q hq).1
    obtain ⟨t, ht, hst⟩ := hTsub.exists_face s hs
    obtain ⟨g, hg⟩ := hT₀aff t ht
    exact ⟨g, hg.mono ((convex_convexHull ℝ _).segment_subset (hst h1) (hst h2))⟩
  have himg : ∀ q ∈ (![1, 1] :: m).zip m, segment ℝ (f q.1) (f q.2) = f '' segment ℝ q.1 q.2 :=
    fun q hq ↦ by
    obtain ⟨g, hg⟩ := haff q hq
    rw [hg (left_mem_segment ℝ _ _), hg (right_mem_segment ℝ _ _), hg.image_eq]
    exact (image_segment ℝ (g : (Fin 2 → ℝ) →ᵃ[ℝ] E) q.1 q.2).symm
  let S' : Set (Finset E) := ⋃ q ∈ (![1, 1] :: m).zip m, {{f q.1, f q.2}, {f q.1}, {f q.2}}
  obtain ⟨K', hK', hKsub, -, hKfull⟩ := exists_subdivision hK ∅
    (S := S') ((List.finite_toSet _).biUnion fun q _ ↦ Set.toFinite _)
  have hS' : ∀ q ∈ (![1, 1] :: m).zip m, {f q.1, f q.2} ∈ S' ∧ {f q.1} ∈ S' ∧ {f q.2} ∈ S' :=
    fun q hq ↦ ⟨mem_biUnion hq (by simp), mem_biUnion hq (by simp), mem_biUnion hq (by simp)⟩
  let d : List (Fin 2 → ℝ) := ![1, 1] :: m
  have hpair : ∀ p ∈ (f ![1, 1] :: m.map f).zip (m.map f), ∃ n : List E,
      (∀ q ∈ (p.1 :: n).zip n,
        (∃ s ∈ K'.faces, q.1 ∈ s ∧ q.2 ∈ s) ∧ segment ℝ q.1 q.2 ⊆ R) ∧
      (p.1 :: n).getLast (List.cons_ne_nil _ _) = p.2 ∧
      pathProd (rimLabel y₀ ρ) (p.1 :: n) = rimLabel y₀ ρ p.1 p.2 := by
    intro p hp
    rw [← List.map_cons, List.zip_map, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simp only [Prod.map_fst, Prod.map_snd]
    obtain ⟨h₂, h₁, h₁'⟩ := hS' q hq
    have hR : segment ℝ (f q.1) (f q.2) ⊆ R := by
      rw [himg q hq]
      rintro _ ⟨w, hw, rfl⟩
      exact hrim ⟨w, (hm q hq).2 hw⟩
    have hsp : segment ℝ (f q.1) (f q.2) ⊆ K'.space := by
      rw [himg q hq, hKsub.space_eq]
      rintro _ ⟨w, hw, rfl⟩
      exact hfm ((hm q hq).2 hw).1
    obtain ⟨n, hn, hlast, hnp⟩ := exists_walk_of_segment hK' hsp (subset_segment_of_full hKfull h₂)
      (singleton_mem_faces_of_full hKfull (hsp (left_mem_segment ℝ _ _)) h₁)
      (singleton_mem_faces_of_full hKfull (hsp (right_mem_segment ℝ _ _)) h₁')
      (ℓ := rimLabel y₀ ρ) fun a ha b hb c hc ↦ rimLabel_mul ρ (convex_segment _ _) hR ha hb hc
    exact ⟨n, fun e he ↦ ⟨(hn e he).1,
      ((convex_segment _ _).segment_subset (hn e he).2.1 (hn e he).2.2).trans hR⟩, hlast, hnp⟩
  obtain ⟨n, hn, hnlast, hnprod⟩ := exists_pathProd_refine (ℓ := rimLabel y₀ ρ)
    (ℓ' := rimLabel y₀ ρ)
    (Q := fun a b ↦ (∃ s ∈ K'.faces, a ∈ s ∧ b ∈ s) ∧ segment ℝ a b ⊆ R)
    (f ![1, 1]) (m.map f) hpair
  have hlab : pathProd (rimLabel y₀ ρ) ((![1, 1] :: m).map f) =
      pathProd (rimLabel y₀ (ρ.comp φ)) (![1, 1] :: m) := by
    suffices ∀ (x : Fin 2 → ℝ) (l : List (Fin 2 → ℝ)),
        (∀ q ∈ (x :: l).zip l, q ∈ (![1, 1] :: m).zip m) →
        pathProd (rimLabel y₀ ρ) ((x :: l).map f) =
          pathProd (rimLabel y₀ (ρ.comp φ)) (x :: l) from this _ _ fun _ h ↦ h
    intro x l
    induction l generalizing x with
    | nil => simp [pathProd]
    | cons y l ih =>
      intro h
      have hq := h (x, y) (by simp)
      obtain ⟨g, hg⟩ := haff _ hq
      simp only [List.map_cons, pathProd] at ih ⊢
      rw [rimLabel_comp ρ φ (fun _ ↦ rfl) (segment_symm ℝ x y ▸ (hm _ hq).2)
          (segment_symm ℝ x y ▸ hg),
        ih y fun q hq ↦ h q (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hq)]
  rw [List.map_cons, hmprod] at hlab
  rw [hlab] at hnprod
  -- close the walk
  have hlast' : (f ![1, 1] :: n).getLast (List.cons_ne_nil _ _) = f ![1, 1] := by
    rw [hnlast]
    simp only [← List.map_cons, List.getLast_map, hmlast]
    simp
  obtain ⟨n', rfl⟩ : ∃ n', n = n' ++ [f ![1, 1]] := by
    rcases eq_or_ne n [] with rfl | hn0
    · simp only [pathProd] at hnprod
      exact absurd hnprod.symm hprod
    · refine ⟨n.dropLast, ?_⟩
      rw [List.getLast_cons hn0] at hlast'
      conv_lhs => rw [← List.dropLast_append_getLast hn0, hlast']
  refine ⟨K', y₀, f ![1, 1] :: n', hK', hKsub, fun p hp ↦ hn p ?_, ?_⟩
  · exact (congrArg (p ∈ ·) (zip_closed (f ![1, 1]) n')).mpr hp
  · rw [rimProd_cons, List.cons_append, hnprod]
    exact hprod

end Canon
