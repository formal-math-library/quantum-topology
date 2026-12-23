/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Graded.Rename
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Mathlib.Data.Set.Finite.Basic

/-!
# Renamings of manifolds with boundary that share their boundary

For an injective renaming of natural numbers, in any position, the new weights at the boundary
triangles can be chosen for all completed complexes with the same cone at the apex at once.  So
an identity between the state sums of two manifolds with the same boundary may be proved after
a renaming.

* `StateSum.coneFaces`: the unordered triangles of a family of triples.
* `StateSum.LabelModel.exists_faceWeights_map`: the simultaneous renaming.
-/

open PreAbstractSimplicialComplex

universe u v w x

namespace StateSum

section Faces

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The sets of entries of a family of triples. -/
def coneFaces (G : Set (V × V × V)) : Set (Finset V) :=
  (fun r => {r.1, r.2.1, r.2.2}) '' G

/-- The entries of a triangle of the cone form one of its faces. -/
theorem mem_coneFaces_of_isConeTriangle {G : Set (V × V × V)} {x y z : V}
    (h : IsConeTriangle G x y z) : ({x, y, z} : Finset V) ∈ coneFaces G := by
  rcases h with h | h
  · exact ⟨_, h, rfl⟩
  · exact ⟨_, h, Finset.insert_comm y x _⟩

variable {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)} {q : V}

/-- A face of the cone at `q` spans a face with `q`. -/
theorem insert_mem_of_mem_coneFaces (hP : K.IsOrientation P) {s : Finset V}
    (hs : s ∈ coneFaces (coneTriples P q)) : insert q s ∈ K.faces := by
  obtain ⟨r, hr, rfl⟩ := hs
  exact insert_mem_of_isConeTriangle hP (Or.inl hr)

omit [DecidableEq W] in
/-- The cone triples of the image of an orientation under a renaming. -/
theorem coneTriples_image (hP : K.IsOrientation P) {f : V → W} {U : Set V} (hf : Set.InjOn f U)
    (hKU : K.vertices ⊆ U) (hq : q ∈ U) :
    coneTriples ((f ∘ ·) '' P) (f q) = Prod.map f (Prod.map f f) '' coneTriples P q := by
  ext ⟨a, b, c⟩
  constructor
  · rintro ⟨v, hv, e⟩
    have hvU : ∀ i, v i ∈ U := fun i =>
      hKU (subset_vertices_of_mem (hP.1 v hv).2 (Finset.mem_image_of_mem v (Finset.mem_univ i)))
    have h0 : v 0 = q := hf (hvU 0) hq (congrFun e 0)
    refine ⟨(v 1, v 2, v 3), ?_, Prod.ext (congrFun e 1) (Prod.ext (congrFun e 2) (congrFun e 3))⟩
    change ![q, v 1, v 2, v 3] ∈ P
    convert hv using 1
    funext i
    fin_cases i
    · exact h0.symm
    all_goals rfl
  · rintro ⟨⟨x, y, z⟩, hr, e⟩
    refine ⟨![q, x, y, z], hr, ?_⟩
    simp only [Prod.map, Prod.mk.injEq] at e
    funext i
    fin_cases i <;> simp [e]

end Faces

namespace LabelModel

variable {k : Type u} [Field k] {J : Type v} {I₀ : Type w} [Fintype I₀]
  {M : LabelModel.{u, v, w, x} k J I₀} {D : M.SwapData}

/-- The new weights of a renaming are one off the image of the cone. -/
theorem lowerFaceWeights_eq_one {V W : Type*} [LinearOrder V] [LinearOrder W] {f : V → W}
    {G : Set (V × V × V)} {β : FaceWeights k J I₀ V} {a b c : W}
    (h : ({a, b, c} : Finset W) ∉ coneFaces (Prod.map f (Prod.map f f) '' G)) :
    lowerFaceWeights D f G β a b c = fun _ _ _ _ => 1 := by
  funext la lb lc j
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨r, hr⟩
  have hs := sortedImage_verts (D := D) (f := f) r.1
  rw [hr] at hs
  obtain ⟨p, hp, hpe⟩ := mem_coneFaces_of_isConeTriangle r.2.2.2
  refine h ⟨Prod.map f (Prod.map f f) p, ⟨p, hp, rfl⟩, ?_⟩
  refine Eq.trans ?_ hs.symm
  have := congrArg (Finset.image f) hpe
  simpa [Finset.image_insert] using this

/-- **Renaming with a common boundary.**  For a renaming `f` of natural numbers that is injective
on a finite set `U` containing `q`, and boundary weights `β` on a cone `G` at `q`, there are
boundary weights on the image of the cone with which the state sum of the deletion of `q` is
kept, the same for all completed complexes on `U` with this cone. -/
theorem exists_faceWeights_map (D : M.SwapData) {f : ℕ → ℕ} {U : Set ℕ} (hU : U.Finite)
    (hf : Set.InjOn f U) {q : ℕ} (hq : q ∈ U) {S : ℕ → ℕ → J → k}
    (hS : ∀ x y, x ≠ y → ∀ j, S y x (D.star j) = S x y j) {de' : ℕ → ℕ → J → k}
    (hde : ∀ x ∈ U, ∀ y ∈ U, de' (f x) (f y) = S x y) (G : Set (ℕ × ℕ × ℕ))
    (hGU : ∀ p ∈ G, p.1 ∈ U ∧ p.2.1 ∈ U ∧ p.2.2 ∈ U)
    (β : FaceWeights k J I₀ ℕ)
    (hβ : ∀ x y z, ({x, y, z} : Finset ℕ) ∉ coneFaces G → β x y z = fun _ _ _ _ => 1) :
    ∃ β' : FaceWeights k J I₀ ℕ,
      (∀ a b c, ({a, b, c} : Finset ℕ) ∉ coneFaces (Prod.map f (Prod.map f f) '' G) →
        β' a b c = fun _ _ _ _ => 1) ∧
      ∀ (K : PreAbstractSimplicialComplex ℕ) (P : Set (Fin 4 → ℕ)), K.IsSingularManifold →
        K.IsOrientation P → K.vertices ⊆ U → coneTriples P q = G →
          faceSum M.gp M.gn de' β' ((K.map f).deletion (f q)) ((f ∘ ·) '' P) =
            faceSum M.gp M.gn S β (K.deletion q) P := by
  classical
  let r : ℕ → ℕ → ℕ := fun n x => if f x < n then f x else n + x
  let R : ℕ → ℕ → ℕ → J → k := fun n a b =>
    S (Function.invFunOn (r n) U a) (Function.invFunOn (r n) U b)
  have hr : ∀ n, Set.InjOn (r n) U := by
    intro n x hx y hy h
    simp only [r] at h
    split_ifs at h with h1 h2 h2
    · exact hf hx hy h
    · omega
    · omega
    · omega
  have hinv : ∀ n, ∀ x ∈ U, Function.invFunOn (r n) U (r n x) = x := fun n x hx =>
    (hr n).leftInvOn_invFunOn hx
  have hR : ∀ n, ∀ x ∈ U, ∀ y ∈ U, R n (r n x) (r n y) = S x y := fun n x hx y hy => by
    simp only [R, hinv n x hx, hinv n y hy]
  have key : ∀ n, ∃ β' : FaceWeights k J I₀ ℕ,
      (∀ a b c, ({a, b, c} : Finset ℕ) ∉ coneFaces (Prod.map (r n) (Prod.map (r n) (r n)) '' G) →
        β' a b c = fun _ _ _ _ => 1) ∧
      ∀ (K : PreAbstractSimplicialComplex ℕ) (P : Set (Fin 4 → ℕ)), K.IsSingularManifold →
        K.IsOrientation P → K.vertices ⊆ U → coneTriples P q = G →
          faceSum M.gp M.gn (R n) β' ((K.map (r n)).deletion (r n q)) ((r n ∘ ·) '' P) =
            faceSum M.gp M.gn S β (K.deletion q) P := by
    intro n
    induction n with
    | zero =>
      have h0 : r 0 = id := funext fun x => by simp [r]
      refine ⟨β, fun a b c h => hβ a b c ?_, fun K P _ _ hKU _ => ?_⟩
      · simpa [h0] using h
      · have hK : K.map (r 0) = K := by
          ext s
          simp [h0, mem_faces_map]
        have hP : (fun v : Fin 4 → ℕ => r 0 ∘ v) '' P = P := by
          simp only [h0, Function.id_comp, Set.image_id']
        simp only [hK, hP]
        rw [show r 0 q = q by simp [h0]]
        refine faceSum_congr M.gp M.gn (fun e => ?_) (fun _ => rfl) (fun _ => Iff.rfl)
        have h1 := hKU (subset_vertices_of_mem e.verts_mem.1
          (show e.1.1 ∈ e.verts by simp [OrdEdge.verts]))
        have h2 := hKU (subset_vertices_of_mem e.verts_mem.1
          (show e.1.2 ∈ e.verts by simp [OrdEdge.verts]))
        have := hR 0 _ h1 _ h2
        simpa [h0] using this
    | succ n ih =>
      obtain ⟨βn, hβn, hsum⟩ := ih
      let g : ℕ → ℕ := fun a => r (n + 1) (Function.invFunOn (r n) U a)
      have hg : ∀ x ∈ U, g (r n x) = r (n + 1) x := fun x hx => by simp only [g, hinv n x hx]
      have hgr : Set.InjOn g (r n '' U) := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
        rw [hg x hx, hg y hy] at h
        rw [hr (n + 1) hx hy h]
      let G' := Prod.map (r n) (Prod.map (r n) (r n)) '' G
      refine ⟨lowerFaceWeights D g G' βn, fun a b c h => lowerFaceWeights_eq_one ?_, ?_⟩
      · rintro ⟨p, ⟨_, ⟨p', hp', rfl⟩, rfl⟩, hpe⟩
        obtain ⟨h1, h2, h3⟩ := hGU p' hp'
        refine h ⟨_, ⟨p', hp', rfl⟩, ?_⟩
        rw [← hpe]
        simp only [Prod.map_fst, Prod.map_snd, hg _ h1, hg _ h2, hg _ h3]
      intro K P hK hP hKU hG
      have hK' := hK.map_of_injOn ((hr n).mono hKU)
      have hP' := hP.map_of_injOn ((hr n).mono hKU)
      have hV : (K.map (r n)).vertices ⊆ r n '' U := by
        rw [vertices_map]
        exact Set.image_mono hKU
      have hG' : coneTriples ((r n ∘ ·) '' P) (r n q) = G' := by
        rw [coneTriples_image hP (hr n) hKU hq, hG]
      have hg' : (K.map (r n)).map g = K.map (r (n + 1)) := by
        rw [map_map]
        exact map_congr fun x hx => hg x (hKU hx)
      have hPg : (g ∘ ·) '' ((r n ∘ ·) '' P) = (fun v => r (n + 1) ∘ v) '' P := by
        rw [Set.image_image]
        refine Set.image_congr fun v hv => funext fun i => hg (v i) (hKU ?_)
        exact subset_vertices_of_mem (hP.1 v hv).2 (Finset.mem_image_of_mem v (Finset.mem_univ i))
      have hins : insert (r n q) (K.map (r n)).vertices ⊆ r n '' U :=
        Set.insert_subset ⟨q, hq, rfl⟩ hV
      have step := faceSum_map_deletion_of_forall_lt (D := D) (M := M) hK' hP' (q := r n q) (f := g)
        (hgr.mono hins)
        (v := n + Function.invFunOn f U n) (S := R n) (de' := R (n + 1)) ?_ ?_ ?_ (β := βn) ?_
      · simp only [hg', hPg, hg q hq, hG'] at step
        rw [step, hsum K P hK hP hKU hG]
      · rintro _ hx' - _ hy' -
        obtain ⟨x, hx, rfl⟩ := hV hx'
        obtain ⟨y, hy, rfl⟩ := hV hy'
        intro hlt hne
        rw [hg x hx, hg y hy]
        have hy1 : f y = n → Function.invFunOn f U n = y := fun e =>
          e ▸ hf.leftInvOn_invFunOn hy
        simp only [r] at hlt hne ⊢
        split_ifs at hlt hne ⊢ <;> omega
      · intro e j
        obtain ⟨x, hx, hxe⟩ := hV (subset_vertices_of_mem e.verts_mem.1
          (show e.1.1 ∈ e.verts by simp [OrdEdge.verts]))
        obtain ⟨y, hy, hye⟩ := hV (subset_vertices_of_mem e.verts_mem.1
          (show e.1.2 ∈ e.verts by simp [OrdEdge.verts]))
        rw [← hxe, ← hye, hR n y hy x hx, hR n x hx y hy]
        refine hS x y (fun h => e.2.1.ne ?_) j
        rw [← hxe, ← hye, h]
      · rintro _ hx' _ hy'
        obtain ⟨x, hx, rfl⟩ := hV hx'
        obtain ⟨y, hy, rfl⟩ := hV hy'
        rw [hg x hx, hg y hy, hR (n + 1) x hx y hy, hR n x hx y hy]
      · intro t ht
        exact hβn _ _ _ fun h => ht (insert_mem_of_mem_coneFaces hP' (hG' ▸ h))
  obtain ⟨N, hN⟩ := (hU.image f).bddAbove
  obtain ⟨β', hβ', hsum⟩ := key (N + 1)
  have hfr : ∀ x ∈ U, r (N + 1) x = f x := fun x hx =>
    if_pos (Nat.lt_succ_of_le (hN ⟨x, hx, rfl⟩))
  refine ⟨β', fun a b c h => hβ' a b c ?_, fun K P hK hP hKU hG => ?_⟩
  · rintro ⟨p, ⟨p', hp', rfl⟩, hpe⟩
    obtain ⟨h1, h2, h3⟩ := hGU p' hp'
    refine h ⟨_, ⟨p', hp', rfl⟩, ?_⟩
    rw [← hpe]
    simp only [Prod.map_fst, Prod.map_snd, hfr _ h1, hfr _ h2, hfr _ h3]
  · rw [← hsum K P hK hP hKU hG, map_congr fun x hx => hfr x (hKU hx), hfr q hq]
    have hPe : (fun v : Fin 4 → ℕ => r (N + 1) ∘ v) '' P = (f ∘ ·) '' P :=
      Set.image_congr fun v hv => funext fun i => hfr (v i) (hKU
        (subset_vertices_of_mem (hP.1 v hv).2 (Finset.mem_image_of_mem v (Finset.mem_univ i))))
    rw [hPe]
    refine faceSum_congr M.gp M.gn (fun e => ?_) (fun _ => rfl) (fun _ => Iff.rfl)
    obtain ⟨x, hx, hxe⟩ := (vertices_map K f ▸ Set.image_mono hKU) (subset_vertices_of_mem
      e.verts_mem.1 (show e.1.1 ∈ e.verts by simp [OrdEdge.verts]))
    obtain ⟨y, hy, hye⟩ := (vertices_map K f ▸ Set.image_mono hKU) (subset_vertices_of_mem
      e.verts_mem.1 (show e.1.2 ∈ e.verts by simp [OrdEdge.verts]))
    rw [← hxe, ← hye, hde x hx y hy]
    have := hR (N + 1) x hx y hy
    rw [hfr x hx, hfr y hy] at this
    exact this.symm

end LabelModel

end StateSum
