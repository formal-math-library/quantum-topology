import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.DrawnWord
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.PlaneHole

/-!
# Words that contain a local word

Crossings and vertices of a plane diagram that form one node are drawn one after the other: the word
leads to the places around the node, a given local word draws what belongs to the node, and maxima
close the rest.

## Main definitions

* `RefinedNotions.TrivalentIsotopy.IsLocalWord`: a word that draws crossings and vertices on
  neighbouring strands.
* `RefinedNotions.TrivalentIsotopy.Contains`: a word of a plane diagram contains a local word.

## Main results

* `RefinedNotions.TrivalentIsotopy.exists_draws_contains_of_length_le`,
  `RefinedNotions.TrivalentIsotopy.exists_draws_contains_or`: a plane diagram is drawn by a word that
  contains a given local word, or one of two opposite ones.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

variable {d : Diagram Bool} {w : List (SimpleTangle Label Vertex)} {l : List (ℕ ⊕ ℕ)}

/-- Strands that have met a crossing or a vertex are joined to the strands beside them. -/
theorem Draws.exists_caps (hτ : Function.Involutive (across d)) {A A' B' B : List (Port × Bool)}
    (h : Draws d w l
      (A ++ A' ++ ((B' ++ A').map fun p => (across d p.1, true)).reverse ++ (B' ++ B))) :
    ∃ w', Draws d (w ++ w') l (A ++ B) := by
  induction B' generalizing w B with
  | nil =>
    induction A' using List.reverseRecOn generalizing w with
    | nil => exact ⟨[], by simpa using h⟩
    | append_singleton A' p ih =>
      have h1 := Draws.cap (A := A ++ A') (B := (A'.map fun p => (across d p.1, true)).reverse ++ B)
        (across d p.1) (Bool.or_true p.2) (by rw [hτ]; simpa using h)
      obtain ⟨w', h2⟩ := ih (by simpa using h1)
      exact ⟨_, List.append_assoc w _ _ ▸ h2⟩
  | cons p B' ih =>
    have h1 := Draws.cap (A := A ++ A' ++ ((B' ++ A').map fun p => (across d p.1, true)).reverse)
      (B := B' ++ B) p.1 (b := p.2) (Bool.true_or _) (by simpa using h)
    obtain ⟨w', h2⟩ := ih (by simpa using h1)
    exact ⟨_, List.append_assoc w _ _ ▸ h2⟩

/-- The word `K` draws the crossings and vertices `t` on neighbouring strands that lead to the
places `W`. The strands above it lead to the other ends of the pieces at the places `R`, from right
to left. -/
def IsLocalWord (d : Diagram Bool) (K : List (SimpleTangle Label Vertex)) (t : List (ℕ ⊕ ℕ))
    (W R : List Port) : Prop :=
  ∀ ⦃w l A M B⦄, M.map Prod.fst = W → Draws d w l (A ++ (M ++ B)) →
    Draws d (w ++ K.map (Layer.whisker (rowEnds d A) (rowEnds d B))) (l ++ t)
      (A ++ ((R.map fun p => (across d p, true)).reverse ++ B))

/-- The word `w` draws the crossings and vertices `l`, and the word `K` in it, between vertical
strands, draws `t`. -/
def Contains (d : Diagram Bool) (K : List (SimpleTangle Label Vertex)) (t : List (ℕ ⊕ ℕ))
    (w : List (SimpleTangle Label Vertex)) (l : List (ℕ ⊕ ℕ)) : Prop :=
  ∃ B C p q l₁ l₂ R, w = B ++ K.map (Layer.whisker p q) ++ C ∧ l = l₁ ++ t ++ l₂ ∧ Draws d B l₁ R

theorem Contains.append {K : List (SimpleTangle Label Vertex)} {t : List (ℕ ⊕ ℕ)}
    (h : Contains d K t w l) (w' : List (SimpleTangle Label Vertex)) (l' : List (ℕ ⊕ ℕ)) :
    Contains d K t (w ++ w') (l ++ l') := by
  obtain ⟨B, C, p, q, l₁, l₂, R, rfl, rfl, h⟩ := h
  exact ⟨B, C ++ w', p, q, l₁, l₂ ++ l', R, by simp, by simp, h⟩

/-- A local word on a part of the places round a node is closed up by maxima. -/
theorem IsLocalWord.exists_draws (hτ : Function.Involutive (across d))
    {K : List (SimpleTangle Label Vertex)} {t : List (ℕ ⊕ ℕ)} {W A' B' : List Port}
    (hK : IsLocalWord d K t W (B' ++ A')) {A M B : List (Port × Bool)}
    (hM : M.map Prod.fst = A' ++ W ++ B') (h : Draws d w l (A ++ (M ++ B))) :
    ∃ w', Draws d (w ++ w') (l ++ t) (A ++ B) ∧ Contains d K t (w ++ w') (l ++ t) := by
  obtain ⟨M, B₁, rfl, hM', rfl⟩ := List.map_eq_append_iff.1 hM
  obtain ⟨A₁, M, rfl, rfl, hW⟩ := List.map_eq_append_iff.1 hM'
  have h1 := hK (A := A ++ A₁) (M := M) (B := B₁ ++ B) hW (by simpa using h)
  obtain ⟨w', h2⟩ := Draws.exists_caps hτ (A := A) (A' := A₁) (B' := B₁) (B := B)
    (by simpa only [← List.map_append, List.map_map, Function.comp_def, List.append_assoc] using h1)
  exact ⟨_, List.append_assoc w _ _ ▸ h2, w, w', _, _, l, [], _, (List.append_assoc ..).symm,
    (List.append_nil _).symm, h⟩

/-- **A plane diagram is drawn by a word that contains a given local word**, when the crossings and
vertices of the local word form one node. -/
theorem exists_draws_contains (h : IsDiagram d) {T s : Multiset (ℕ ⊕ ℕ)} (hs : nodes d = T + s)
    {H : List Port} (hP : IsPlane (across d) (H ::ₘ outer d ::ₘ s.map (around d)))
    (hH : ∀ p ∈ H, p ∈ ports d)
    {S : List (SimpleTangle Label Vertex) → List (ℕ ⊕ ℕ) → Prop}
    (hS : ∀ K t, S K t → (t : Multiset _) = T)
    {C : List Port → Prop} (hC : ∀ M, C M → H ~r M ∧ ∃ K t W A' B', S K t ∧
      IsLocalWord d K t W (B' ++ A') ∧ M = A' ++ W ++ B')
    (hCH : C H) (hCr : ∀ x M, H ~r x :: M → C (x :: M) ∨ C (M ++ [x])) :
    ∃ (K : List (SimpleTangle Label Vertex)) (t : List (ℕ ⊕ ℕ))
      (w : List (SimpleTangle Label Vertex)) (l : List (ℕ ⊕ ℕ)) (row : List (Port × Bool)),
      S K t ∧ Contains d K t w l ∧ (l : Multiset (ℕ ⊕ ℕ)) = nodes d ∧
        row.map Prod.fst = outer d ∧ Draws d w l row := by
  have hτ := involutive_across h.1 h.2.2.1
  have key : ∀ (u : Multiset (Option (ℕ ⊕ ℕ))) (m : List Port),
      Drawn (across d) (fun (o : Option (ℕ ⊕ ℕ)) M => o.elim (C M) fun v => around d v ~r M) u m →
      (∀ v, some v ∈ u → v ∈ nodes d) → (∀ p ∈ m, p ∈ ports d) →
      ∃ (w : List (SimpleTangle Label Vertex)) (l : List (ℕ ⊕ ℕ)) (row : List (Port × Bool)),
        (l : Multiset (ℕ ⊕ ℕ)) = u.bind (fun o => o.elim T fun v => {v}) ∧
        row.map Prod.fst = m ∧ Draws d w l row ∧
        (none ∈ u → ∃ K t, S K t ∧ Contains d K t w l) := by
    intro u m hD
    induction hD with
    | nil => exact fun _ _ => ⟨_, _, _, rfl, rfl, .circles, by simp⟩
    | @edge u A B x _ ih =>
      intro hu hm
      obtain ⟨w, l, row, e, hr, h, hK⟩ := ih hu fun p hp => hm p (by simp at hp ⊢; tauto)
      obtain ⟨A, B, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hr
      refine ⟨_, l, _, e, by simp, h.cup x (hm x (by simp)), fun hu => ?_⟩
      obtain ⟨K, t, hS, hK⟩ := hK hu
      exact ⟨K, t, hS, by simpa using hK.append _ []⟩
    | @node u A B M v hM _ ih =>
      intro hu hm
      have hMp : ∀ p ∈ M, p ∈ ports d := by
        rcases v with _ | v
        · exact fun p hp => hH p ((hC M hM).1.mem_iff.2 hp)
        · intro p hp
          rw [← Multiset.mem_coe, ← ends_around h.2.1]
          exact mem_ends.2 ⟨_, Multiset.mem_cons_of_mem
            (Multiset.mem_map_of_mem _ (hu v (by simp))), (List.IsRotated.mem_iff hM).2 hp⟩
      obtain ⟨w, l, row, e, hr, h', hK⟩ := ih (fun v hv => hu v (by simp [hv])) fun p hp => by
        rcases List.mem_append.1 hp with hp | hp
        · exact hm p (by simp [hp])
        rcases List.mem_append.1 hp with hp | hp
        exacts [hMp p hp, hm p (by simp [hp])]
      obtain ⟨A, N, rfl, rfl, hN⟩ := List.map_eq_append_iff.1 hr
      obtain ⟨M, B, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hN
      rcases v with _ | v
      · obtain ⟨-, K, t, W, A', B', hKt, hW, hM⟩ := hC _ hM
        obtain ⟨w', h1, h2⟩ := hW.exists_draws hτ hM h'
        refine ⟨_, _, _, ?_, by simp, h1, fun _ => ⟨K, t, hKt, h2⟩⟩
        rw [← Multiset.coe_add, e, hS K t hKt, Multiset.cons_bind, add_comm]
        rfl
      · obtain ⟨U, V, e', hM⟩ : ∃ U V, around d v = U ++ V ∧ M.map Prod.fst = V ++ U := by
          obtain ⟨n, hn⟩ := hM
          exact ⟨_, _, (List.take_append_drop (n % (around d v).length) _).symm,
            hn.symm.trans List.rotate_eq_drop_append_take_mod⟩
        obtain ⟨w', h1⟩ := h'.exists_node hτ (hu v (by simp)) e' hM
        refine ⟨_, _, _, ?_, by simp, h1, fun hn => ?_⟩
        · rw [← Multiset.coe_add, e, Multiset.cons_bind, add_comm]
          rfl
        · obtain ⟨K, t, hKt, hK⟩ := hK (by simpa using hn)
          exact ⟨K, t, hKt, hK.append _ _⟩
  obtain ⟨w, l, row, e, hr, h', hK⟩ := key _ _ (hP.drawn hτ hCH hCr) (fun v hv => by
      rw [hs]
      simp at hv
      simp [hv]) fun p hp => by
    rw [← Multiset.mem_coe, ← ends_around h.2.1]
    exact mem_ends.2 ⟨_, Multiset.mem_cons_self _ _, hp⟩
  obtain ⟨K, t, hKt, hK⟩ := hK (by simp)
  refine ⟨K, t, w, l, row, hKt, hK, ?_, hr, h'⟩
  rw [e, hs, Multiset.cons_bind, Multiset.bind_map]
  exact congrArg (T + ·) ((Multiset.bind_singleton s id).trans (Multiset.map_id s))

/-- A rotation of two words leaves one of them whole. -/
theorem exists_of_append_isRotated {α : Type*} {W R M : List α} (h : W ++ R ~r M) :
    (∃ A B, M = A ++ W ++ B ∧ R = B ++ A) ∨ ∃ A B, M = A ++ R ++ B ∧ W = B ++ A := by
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.1 h
  rcases le_total n W.length with hn' | hn'
  · refine .inr ⟨W.drop n, W.take n, ?_, (List.take_append_drop n W).symm⟩
    rw [List.rotate_eq_drop_append_take hn, List.drop_append_of_le_length hn',
      List.take_append_of_le_length hn']
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn'
    refine .inl ⟨R.drop m, R.take m, ?_, (List.take_append_drop m R).symm⟩
    rw [List.rotate_eq_drop_append_take hn, List.drop_append, List.take_append,
      List.drop_eq_nil_of_le hn', List.take_of_length_le hn']
    simp

/-- **A plane diagram is drawn by a word that contains one of two opposite local words** at a node
that some crossings and vertices form. -/
theorem exists_draws_contains_or (h : IsDiagram d) {T s : Multiset (ℕ ⊕ ℕ)} (hs : nodes d = T + s)
    {W R : List Port} (hP : IsPlane (across d) ((W ++ R) ::ₘ outer d ::ₘ s.map (around d)))
    (hH : ∀ p ∈ W ++ R, p ∈ ports d) {K K' : List (SimpleTangle Label Vertex)} {t t' : List (ℕ ⊕ ℕ)}
    (ht : (t : Multiset _) = T) (ht' : (t' : Multiset _) = T) (hK : IsLocalWord d K t W R)
    (hK' : IsLocalWord d K' t' R W) :
    ∃ (w : List (SimpleTangle Label Vertex)) (l : List (ℕ ⊕ ℕ)) (row : List (Port × Bool)),
      (Contains d K t w l ∨ Contains d K' t' w l) ∧ (l : Multiset (ℕ ⊕ ℕ)) = nodes d ∧
        row.map Prod.fst = outer d ∧ Draws d w l row := by
  have hC : ∀ M, W ++ R ~r M → W ++ R ~r M ∧ ∃ K₀ t₀ W₀ A B, (K₀ = K ∧ t₀ = t ∨ K₀ = K' ∧ t₀ = t') ∧
      IsLocalWord d K₀ t₀ W₀ (B ++ A) ∧ M = A ++ W₀ ++ B := fun M hM => by
    refine ⟨hM, ?_⟩
    rcases exists_of_append_isRotated hM with ⟨A, B, rfl, rfl⟩ | ⟨A, B, rfl, rfl⟩
    exacts [⟨K, t, W, A, B, .inl ⟨rfl, rfl⟩, hK, rfl⟩, ⟨K', t', R, A, B, .inr ⟨rfl, rfl⟩, hK', rfl⟩]
  obtain ⟨K₀, t₀, w, l, row, hS, hc, h⟩ := exists_draws_contains h hs hP hH
    (S := fun K₀ t₀ => K₀ = K ∧ t₀ = t ∨ K₀ = K' ∧ t₀ = t')
    (by rintro _ _ (⟨-, rfl⟩ | ⟨-, rfl⟩) <;> assumption) hC (.refl _) fun x M hM => .inl hM
  exact ⟨w, l, row, hS.imp (by rintro ⟨rfl, rfl⟩; exact hc) (by rintro ⟨rfl, rfl⟩; exact hc), h⟩

/-- **A plane diagram is drawn by a word that contains a given local word** with at most two lower
strands, at a node that some crossings and vertices form. -/
theorem exists_draws_contains_of_length_le (h : IsDiagram d) {T s : Multiset (ℕ ⊕ ℕ)}
    (hs : nodes d = T + s) {W R : List Port}
    (hP : IsPlane (across d) ((W ++ R) ::ₘ outer d ::ₘ s.map (around d)))
    (hH : ∀ p ∈ W ++ R, p ∈ ports d) {K : List (SimpleTangle Label Vertex)} {t : List (ℕ ⊕ ℕ)}
    (ht : (t : Multiset _) = T) (hK : IsLocalWord d K t W R) (hW : W.length ≤ 2) :
    ∃ (w : List (SimpleTangle Label Vertex)) (l : List (ℕ ⊕ ℕ)) (row : List (Port × Bool)),
      Contains d K t w l ∧ (l : Multiset (ℕ ⊕ ℕ)) = nodes d ∧
        row.map Prod.fst = outer d ∧ Draws d w l row := by
  obtain ⟨_, _, w, l, row, ⟨rfl, rfl⟩, h⟩ := exists_draws_contains h hs hP hH
    (S := fun K₀ t₀ => K₀ = K ∧ t₀ = t) (C := fun M => ∃ A B, M = A ++ W ++ B ∧ R = B ++ A)
    (by rintro _ _ ⟨-, rfl⟩; assumption)
    (by
      rintro _ ⟨A, B, rfl, rfl⟩
      refine ⟨?_, K, t, W, A, B, ⟨rfl, rfl⟩, hK, rfl⟩
      rw [← List.append_assoc, List.append_assoc A]
      exact List.isRotated_append)
    ⟨[], R, by simp⟩ (fun x M hM => by
      rcases exists_of_append_isRotated hM with h1 | ⟨A, B, h1, rfl⟩
      · exact .inl h1
      · obtain - | ⟨a, A⟩ := A
        · exact .inl ⟨R, [], by simpa using h1⟩
        obtain - | ⟨b, B⟩ := B
        · exact .inl ⟨[], R, by simpa using h1⟩
        rw [List.length_append, List.length_cons, List.length_cons] at hW
        obtain rfl : A = [] := List.eq_nil_of_length_eq_zero (by omega)
        obtain rfl : B = [] := List.eq_nil_of_length_eq_zero (by omega)
        obtain ⟨rfl, rfl⟩ := List.cons.inj h1
        exact .inr ⟨R, [], by simp⟩)
  exact ⟨w, l, row, h⟩

end RefinedNotions.TrivalentIsotopy
