/-
The two ways of erasing an arc of the braiding with subdivided paths.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidSteps
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidTransfer
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorErasures

/-!
# The branches of a braiding on paths

When the six paths of a braiding are given step by step, the outer arcs lie between two cells and
two vertices.  After either is erased, the evaluations reached by erasing the inner vertices of
the others, the circles and the middle arc in any order, differ by the braiding.

## Main results

* `IsBraidSteps.face_ne_and_vert_ne`: the two sides and ends of the outer arcs.
* `IsBraidSteps.exists_evaluations`: the evaluations.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]
  {D V E F : Type t} [Finite D] {N : ℕ} {M : CombinatorialMapB D V E F}
  {p : Fin 6 → Fin (N + 1) → D} {o : Orientation M} {base : F → D}

namespace IsBraidSteps

section Chain

variable [RightRigidCategory C]
  (h : IsBraidSteps M p) (ho : ∀ i (a : Fin N), o.1 (p i a.succ) = o.1 (p i a.castSucc))
  (hb : ∀ f, M.face (base f) = f)
  (hbS : ∀ f, base f ∈ [p 0 0, p 3 0, p 4 0, p 5 0, M.flip (p 0 (Fin.last N)), p 1 0,
    M.flip (p 4 (Fin.last N)), M.flip (p 1 (Fin.last N)), p 2 0, M.flip (p 5 (Fin.last N)),
    M.flip (p 3 (Fin.last N)), M.flip (p 2 (Fin.last N))])
  (Z : F → Option (Center C))

include h in
/-- The darts at marked points avoid the inner points of some of the paths. -/
theorem ne_pathVertices {x : D} {is : List (Fin 6)}
    (hx : x ∈ [p 0 0, p 3 0, p 4 0, p 5 0, M.flip (p 0 (Fin.last N)), p 1 0,
      M.flip (p 4 (Fin.last N)), M.flip (p 1 (Fin.last N)), p 2 0, M.flip (p 5 (Fin.last N)),
      M.flip (p 3 (Fin.last N)), M.flip (p 2 (Fin.last N))]) :
    ∀ v ∈ is.flatMap (pathVertices p), x ≠ v ∧ x ≠ M.rot v := fun v hv => by
  obtain ⟨i, -, hv⟩ := List.mem_flatMap.1 hv
  exact (h.mem_ends_iff _).1 hx i v hv

include k h ho hb hbS Z in
/-- **The two sides and the two ends of the outer arcs are different.** -/
theorem face_ne_and_vert_ne {i : Fin 6} (hi : i = 3 ∨ i = 5) :
    M.face (p i 0) ≠ M.face (M.flip (p i (Fin.last N))) ∧
      M.vert (p i 0) ≠ M.vert (M.flip (p i (Fin.last N))) := by
  obtain ⟨D', V', E', F', _, M', o', base', Z', ι, T, P⟩ :=
    h.exists_vertexChain k ho hb hbS Z (List.nodup_finRange 6)
  obtain ⟨U, E₀, E₁, E₂, L, R, -, hE₀, -, hE₂, -, -, ⟨-, f₀, -, f₂, -, -⟩, hK⟩ :=
    h.isBraidPaths.isBraidMap_of_chain P fun x => by
      rw [P.mem_range_iff k, h.mem_ends_iff]
      simp only [List.mem_flatMap, List.mem_finRange, true_and, forall_exists_index]
      exact forall_comm
  obtain ⟨s1, s2, s3, -, s5, s6, s7, s8, -⟩ := hK.steps
  have hface : ∀ x, M'.face ((M'.rot⁻¹ * M'.flip) x) = M'.face x := fun x =>
    ((M'.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm
  have hne := hK.cells.1
  obtain ⟨hv, hv', -, -⟩ := hK.vertices
  obtain ⟨-, h2, h3, -⟩ := hK.rot_outer
  obtain ⟨-, h10, -⟩ := hK.rot_right
  rcases hi with rfl | rfl
  · rw [← hE₀, ← f₀, Ne, Ne, ← P.face_eq_iff k, ← P.vert_eq_iff k]
    refine ⟨fun e => hne ?_, fun e => hv' ?_⟩
    · have e₁ : M'.face E₂ = M'.face (M'.flip E₀) := by rw [← s2, hface, ← s1, hface]
      have e₂ : M'.face (M'.flip E₂) = M'.face E₀ := by
        rw [← s8, hface, ← s7, hface, ← s6, hface, ← s5, hface]
      rw [e₁, e₂, e]
    · have e₁ : M'.vert E₂ = M'.vert E₀ := by
        rw [← h3, M'.vert_rot_eq, ← h2, M'.vert_rot_eq]
      rw [← h10, M'.vert_rot_eq] at e
      exact (e₁.trans e).symm
  · rw [← hE₂, ← f₂, Ne, Ne, ← P.face_eq_iff k, ← P.vert_eq_iff k]
    exact ⟨hne, hv'.symm⟩

end Chain

section Evaluations

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  {D₀ V₀ E₀ F₀ D₂ V₂ E₂ F₂ Dn₀ Vn₀ En₀ Fn₀ Dn₂ Vn₂ En₂ Fn₂ : Type t}
  [Finite D₀] [Finite D₂] [Finite Dn₀] [Finite Dn₂]
  {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N₀ : CombinatorialMapB Dn₀ Vn₀ En₀ Fn₀} {N₂ : CombinatorialMapB Dn₂ Vn₂ En₂ Fn₂}
  {o₀ : Orientation M₀} {o₂ : Orientation M₂} {q₀ : Orientation N₀} {q₂ : Orientation N₂}
  {b₀ bB : F₀ → D₀} {b₂ : F₂ → D₂} {a₀ : Fn₀ → Dn₀} {a₂ : Fn₂ → Dn₂}
  {Z : F → Option (Center C)} {Z₀ : F₀ → Option (Center C)} {Z₂ : F₂ → Option (Center C)}
  {W₀ : Fn₀ → Option (Center C)} {W₂ : Fn₂ → Option (Center C)}
  {ι₀ : D₀ → D} {ι₂ : D₂ → D} {κ₀ : Dn₀ → D₀} {κ₂ : Dn₂ → D₂} {d₀ : D₀} {d₂ : D₂}
  {T₀ : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M₀ o₀ b₀ Z₀}
  {T₂ : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M₂ o₂ b₂ Z₂}

/-- **The evaluations after the two branches differ by the braiding.** -/
theorem exists_evaluations (h : IsBraidSteps M p) {is : List (Fin 6)}
    (his : is.Perm [0, 1, 2, 4])
    (ho : ∀ i (a : Fin N), o.1 (p i a.succ) = o.1 (p i a.castSucc))
    (hb : ∀ f, M.face (base f) = f)
    (hbS : ∀ f, base f ∈ [p 0 0, p 3 0, p 4 0, p 5 0, M.flip (p 0 (Fin.last N)), p 1 0,
      M.flip (p 4 (Fin.last N)), M.flip (p 1 (Fin.last N)), p 2 0, M.flip (p 5 (Fin.last N)),
      M.flip (p 3 (Fin.last N)), M.flip (p 2 (Fin.last N))])
    (P₂ : VertexChain k M o base Z M₂ o₂ b₂ Z₂ ι₂ (pathVertices p 5) T₂)
    (hd₂ : ι₂ d₂ = M.flip (p 5 (Fin.last N))) (hd₂' : ι₂ (M₂.flip d₂) = p 5 0)
    (hc₂ : EraseCompatible M₂ N₂ κ₂ d₂ o₂ q₂ b₂ a₂)
    (hn₂ : W₂ (hc₂.1.faceMap (M₂.face d₂)) = none) (hW₂ : ∀ f, W₂ (hc₂.1.faceMap f) = Z₂ f)
    (P₀ : VertexChain k M o base Z M₀ o₀ b₀ Z₀ ι₀ (pathVertices p 3) T₀)
    (hd₀ : ι₀ d₀ = p 3 0) (hd₀' : ι₀ (M₀.flip d₀) = M.flip (p 3 (Fin.last N)))
    (hB : ∀ f, M₀.face (b₀ f) = M₀.face (bB f)) (hBY : ∀ f, Z₀ f ≠ none → b₀ f = bB f)
    (hoff : ∀ f, f ≠ M₀.face d₀ → f ≠ M₀.face (M₀.flip d₀) → b₀ f = bB f)
    (hc₀ : EraseCompatible M₀ N₀ κ₀ d₀ o₀ q₀ bB a₀)
    (hn₀ : W₀ (hc₀.1.faceMap (M₀.face d₀)) = none) (hW₀ : ∀ f, W₀ (hc₀.1.faceMap f) = Z₀ f) :
    ∃ (R₂ X₂ Y₂ J₂ : Type t) (_ : Finite R₂) (K₂ : CombinatorialMapB R₂ X₂ Y₂ J₂)
      (s₂ : Orientation K₂) (g₂ : J₂ → R₂) (U₂ : J₂ → Option (Center C)) (μ₂ : R₂ → Dn₂)
      (m₂ : List Dn₂)
      (A₂ : extendedSpace k C N₂ q₂ a₂ W₂ →ₗ[k] extendedSpace k C K₂ s₂ g₂ U₂)
      (f₂ : J₂) (h₂ : IsTreeSphere K₂ g₂ U₂ f₂ (spike (leaf nil) (spike (leaf nil) (leaf nil))))
      (R₀ X₀ Y₀ J₀ : Type t) (_ : Finite R₀) (K₀ : CombinatorialMapB R₀ X₀ Y₀ J₀)
      (s₀ : Orientation K₀) (g₀ g₀' : J₀ → R₀) (U₀ : J₀ → Option (Center C)) (μ₀ : R₀ → Dn₀)
      (m₀ : List Dn₀)
      (A₀ : extendedSpace k C N₀ q₀ a₀ W₀ →ₗ[k] extendedSpace k C K₀ s₀ g₀ U₀)
      (hg₀ : ∀ f, K₀.face (g₀ f) = K₀.face (g₀' f)) (hgY : ∀ f, U₀ f ≠ none → g₀ f = g₀' f)
      (f₀ : J₀) (h₀ : IsTreeSphere K₀ g₀' U₀ f₀ (spike (leaf nil) (spike (leaf nil) (leaf nil)))),
      VertexChain k N₂ q₂ a₂ W₂ K₂ s₂ g₂ U₂ μ₂ m₂ A₂ ∧
      m₂.map (ι₂ ∘ κ₂) = pathVertices p 3 ++ is.flatMap (pathVertices p) ∧
      ι₂ (κ₂ (μ₂ (g₂ f₂))) = p 4 0 ∧
      VertexChain k N₀ q₀ a₀ W₀ K₀ s₀ g₀ U₀ μ₀ m₀ A₀ ∧
      m₀.map (ι₀ ∘ κ₀) = pathVertices p 5 ++ is.flatMap (pathVertices p) ∧
      ι₀ (κ₀ (μ₀ (g₀' f₀))) = p 5 0 ∧
      let B := treeColour (Z (M.face (M.flip (p 2 (Fin.last N))))) ⊗ 𝟙_ (Center C)
      let S := treeColour (Z (M.face (M.flip (p 1 (Fin.last N))))) ⊗ 𝟙_ (Center C)
      let A := treeColour (Z (M.face (M.flip (p 0 (Fin.last N))))) ⊗ 𝟙_ (Center C)
      ∃ (r₀ : treeBlock K₀ g₀' U₀ f₀ (spike (leaf nil) (spike (leaf nil) (leaf nil))) = B ⊗ (S ⊗ A))
        (r₂ : S ⊗ (B ⊗ A) =
          treeBlock K₂ g₂ U₂ f₂ (spike (leaf nil) (spike (leaf nil) (leaf nil)))),
        ∀ x : extendedSpace k C M o base Z,
          evalTree k s₂ h₂ (A₂ (extendedEraseEdgeNet k hc₂ hn₂
              (extendedPrecomp (fun f => eqToHom (congrArg discSource (hW₂ f))) (T₂ x)))) =
            evalTree k s₀ h₀ (extendedRebase k s₀ hg₀ hgY (A₀ (extendedEraseEdgeNet k hc₀ hn₀
              (extendedPrecomp (fun f => eqToHom (congrArg discSource (hW₀ f)))
                (extendedRebase k o₀ hB hBY (T₀ x)))))) ≫
              (eqToHom r₀ ≫ (α_ B S A).inv ≫ (β_ B S).hom ▷ A ≫ (α_ S B A).hom ≫ eqToHom r₂).f := by
  have hne : ∀ {i j : Fin 6}, i ≠ j → ∀ a b : Fin (N + 1), p i a ≠ p j b ∧
      p i a ≠ M.flip (p j b) ∧ M.flip (p i a) ≠ p j b ∧ M.flip (p i a) ≠ M.flip (p j b) :=
    fun {i j} hij a b => by
      have key : ∀ s t, (cond s (p i a) (M.flip (p i a))) ≠ cond t (p j b) (M.flip (p j b)) :=
        fun s t e => hij (congrArg Prod.fst
          (h.bijective.1 (a₁ := (i, a, s)) (a₂ := (j, b, t)) e))
      exact ⟨key true true, key true false, key false true, key false false⟩
  have hBS : ∀ f, ι₀ (bB f) ∈ [p 0 0, p 3 0, p 4 0, p 5 0, M.flip (p 0 (Fin.last N)), p 1 0,
      M.flip (p 4 (Fin.last N)), M.flip (p 1 (Fin.last N)), p 2 0, M.flip (p 5 (Fin.last N)),
      M.flip (p 3 (Fin.last N)), M.flip (p 2 (Fin.last N))] := fun f => by
    by_cases h₁ : f = M₀.face d₀
    · rw [h₁, hc₀.2.2.1, hd₀]
      simp
    by_cases h₂ : f = M₀.face (M₀.flip d₀)
    · rw [h₂, hc₀.2.2.2.1, hd₀']
      simp
    rw [← hoff f h₁ h₂, ← P₀.base_eq k hb f]
    exact hbS _
  have hnd : is.Nodup := his.nodup_iff.2 (by decide)
  refine h.isBraidPaths.exists_evaluations (l₀ := pathVertices p 3) (l₂ := pathVertices p 5)
    (lr := is.flatMap (pathVertices p)) hb hbS (fun x => ?_)
    (fun v hv w hw x hx => ?_) (fun v hv => ?_) (h.nodup_vertices hnd)
    (fun v hv w hw => ?_) (fun l v r e => h.pathVertices_reached e) P₂ hd₂ hd₂' hc₂ hn₂
    hW₂ P₀ hd₀ hd₀' hB hBY hoff hBS hc₀ hn₀ hW₀
  · rw [h.mem_ends_iff]
    simp only [List.mem_append, List.mem_flatMap, his.mem_iff]
    refine ⟨fun H v hv => ?_, fun H i v hv => H v ?_⟩
    · rcases hv with (hv | hv) | ⟨i, -, hv⟩
      exacts [H 3 v hv, H 5 v hv, H i v hv]
    · fin_cases i <;> simp_all
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hw
    rw [(h.inner 5 b).2]
    simp only [(h.inner 3 a).2, M.flip_flip, List.mem_cons, List.not_mem_nil, or_false] at hx
    have h35 : (3 : Fin 6) ≠ 5 := by decide
    rcases hx with rfl | rfl | rfl
    exacts [⟨(hne h35 _ _).1, (hne h35 _ _).2.1⟩, ⟨(hne h35 _ _).2.2.1, (hne h35 _ _).2.2.2⟩,
      ⟨(hne h35 _ _).1, (hne h35 _ _).2.1⟩]
  · obtain ⟨i, -, hv⟩ := List.mem_flatMap.1 hv
    exact ⟨(h.rot_pathVertices hv).1, (h.rot_pathVertices hv).2, h.orientation_pathVertices ho hv⟩
  · obtain ⟨i, hi, hv⟩ := List.mem_flatMap.1 hv
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv
    obtain ⟨j, hj, b, rfl⟩ : ∃ j ∈ ([3, 5] : List (Fin 6)), ∃ b : Fin N, w = p j b.succ := by
      rcases List.mem_append.1 hw with hw | hw <;> obtain ⟨b, -, rfl⟩ := List.mem_map.1 hw
      exacts [⟨3, by simp, b, rfl⟩, ⟨5, by simp, b, rfl⟩]
    have hij : i ≠ j := by
      rintro rfl
      have := his.mem_iff.1 hi
      simp only [List.mem_cons, List.not_mem_nil] at this hj
      grind
    rw [(h.inner j b).2]
    exact ⟨(hne hij _ _).1, (hne hij _ _).2.1⟩

end Evaluations

end IsBraidSteps

end ShortProofs.TuraevViroExtended
