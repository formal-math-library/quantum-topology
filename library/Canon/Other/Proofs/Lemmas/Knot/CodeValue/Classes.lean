import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Vertex

/-!
# Vertices up to turning

Vertices that differ by turning slots round and by isotopy form one class. A vertex without
repeated slots has only one representative with given slots, up to isotopy.
-/

namespace Canon.CodeValue

variable {κ X : Type} {e : X → End κ}

namespace Vertex

/-- One vertex turned round is the other, up to isotopy. -/
def Rot (u v : Vertex e) : Prop :=
  ∃ (A B : List X) (h : u.slots = A ++ B), (u.turn A B h).Iso v

theorem Rot.of_iso {u v : Vertex e} (h : u.Iso v) : u.Rot v :=
  ⟨[], u.slots, rfl, (turn_nil u rfl).trans h⟩

theorem rot_turn (u : Vertex e) (A B : List X) (h : u.slots = A ++ B) : u.Rot (u.turn A B h) :=
  ⟨A, B, h, .refl _⟩

theorem Rot.refl (u : Vertex e) : u.Rot u := .of_iso (.refl u)

/-- Turning back after turning. -/
theorem turn_turn_back (u : Vertex e) (A B : List X) (h : u.slots = A ++ B)
    (h' : (u.turn A B h).slots = B ++ A) : ((u.turn A B h).turn B A h').Iso u := by
  have h₀ : u.slots = A ++ (B ++ []) := by simpa using h
  have h₁ := turn_turn u A B [] h₀ (by simp [turn])
  have h₂ : u.slots = (A ++ B) ++ [] := by simpa using h
  have h₃ : (u.turn (A ++ B) [] h₂).Iso u := by
    have := turn_all u (List.append_nil _).symm
    simp only [h] at this
    exact this
  have e₁ : ((u.turn A B h).turn B A h').Iso ((u.turn A (B ++ []) h₀).turn B ([] ++ A)
      (by simp [turn])) := Iso.of_eq (by simp [turn]) (by simp [turn])
  exact e₁.trans (h₁.trans h₃)

theorem Rot.symm {u v : Vertex e} : u.Rot v → v.Rot u := by
  rintro ⟨A, B, h, i⟩
  have hv : v.slots = B ++ A := i.1.symm
  exact ⟨B, A, hv, ((i.symm.turn hv rfl).trans (turn_turn_back u A B h rfl))⟩

theorem Rot.trans {u v w : Vertex e} : u.Rot v → v.Rot w → u.Rot w := by
  rintro ⟨A, B, h, i⟩ ⟨C, D, h', j⟩
  have hv : v.slots = B ++ A := i.1.symm
  have k : ((u.turn A B h).turn C D (i.1.trans h')).Iso w := (i.turn _ h').trans j
  rcases List.append_eq_append_iff.1 (h'.symm.trans hv) with ⟨C', hB, hD⟩ | ⟨A', hC, hA⟩
  · refine ⟨A ++ C, C', by simp [h, hB], ?_⟩
    subst hB hD
    exact (turn_turn u A C C' h (by simp [turn])).symm.trans k
  · refine ⟨A', D ++ B, by simp [h, hA], ?_⟩
    subst hC hA
    have hU : (u.turn (A' ++ D) B h).slots = B ++ (A' ++ D) := rfl
    have h₁ := turn_turn (u.turn (A' ++ D) B h) B A' D hU (by simp [turn])
    have h₂ := (turn_turn_back u (A' ++ D) B h hU).turn (A := A') (B := D ++ B)
      (by simp [turn]) (by simp [h])
    exact h₂.symm.trans (h₁.trans k)

/-- Without repeated slots, only one representative has given slots. -/
theorem Rot.iso {u v : Vertex e} (h : u.Rot v) (hn : u.slots.Nodup) (hs : u.slots = v.slots) :
    u.Iso v := by
  obtain ⟨A, B, hu, i⟩ := h
  have heq : A ++ B = B ++ A := hu.symm.trans (hs.trans i.1.symm)
  rcases A with _ | ⟨a, A⟩
  · exact (Iso.of_eq (by simp [turn, hu]) (by simp [turn, SlicedTangle.cupsWord,
      SlicedTangle.capsWord])).trans i
  rcases B with _ | ⟨b, B⟩
  · have := turn_all u (List.append_nil _).symm
    simp only [hu, List.append_nil] at this
    exact this.symm.trans ((Iso.of_eq rfl rfl).trans i)
  · exfalso
    rw [hu, List.nodup_append] at hn
    have hab : a = b := by simpa using congrArg List.head? heq
    exact hn.2.2 a List.mem_cons_self b List.mem_cons_self hab

theorem Rot.isRotated {u v : Vertex e} : u.Rot v → u.slots ~r v.slots := by
  rintro ⟨A, B, h, i⟩
  rw [h, ← i.1]
  exact List.isRotated_append

/-- Turning a list of slots round passes by a vertex put in after them. -/
theorem turn_insert_list (u v : Vertex e) :
    ∀ (A₁ A B : List X) (h : u.slots = A₁ ++ (A ++ B)) (h₀ : u.slots = (A₁ ++ A) ++ B)
      (h₁ : (u.insert v (A₁ ++ A) B h₀).slots = A₁ ++ (A ++ (v.slots ++ B)))
      (h₂ : (u.turn A₁ (A ++ B) h).slots = A ++ (B ++ A₁)),
    ((u.insert v (A₁ ++ A) B h₀).turn A₁ (A ++ (v.slots ++ B)) h₁).Iso
      ((u.turn A₁ (A ++ B) h).insert v A (B ++ A₁) h₂) := by
  intro A₁
  induction A₁ generalizing u with
  | nil =>
    intro A B h h₀ h₁ h₂
    exact Iso.of_eq (by simp [turn, insert])
      (by simp [turn, insert, SlicedTangle.cupsWord, SlicedTangle.capsWord])
  | cons a A₁ ih =>
    intro A B h h₀ h₁ h₂
    have s₁ := turn_insert u v a (A₁ ++ A) B (by simpa using h₀)
      (by simp [insert]) (by simp [turn])
    have t₁ : (u.turn [a] ((A₁ ++ A) ++ B) (by simpa using h)).slots = A₁ ++ (A ++ (B ++ [a])) := by
      simp [turn]
    have s₂ := ih (u.turn [a] ((A₁ ++ A) ++ B) (by simpa using h)) A (B ++ [a]) t₁ (by simp [turn])
      (by simp [insert]) (by simp [turn])
    have d₁ := turn_turn (u.insert v (a :: A₁ ++ A) B h₀) [a] A₁ (A ++ (v.slots ++ B))
      (by simp [insert]) (by simp [turn, insert])
    have d₂ := turn_turn u [a] A₁ (A ++ B) (by simpa using h) (by simp [turn])
    refine (d₁.symm.trans ?_).trans ((d₂.insert (Iso.refl v) (A := A) (B := B ++ (a :: A₁))
      (by simp [turn]) (by simp [turn])).trans (Iso.of_eq rfl rfl))
    refine ((Iso.of_eq (by simp [turn]) (by simp [turn])).trans (s₁.turn
      (A := A₁) (B := A ++ (v.slots ++ (B ++ [a]))) (by simp [insert, turn])
      (by simp [insert, turn]))).trans (s₂.trans (Iso.of_eq (by simp [insert, turn])
        (by simp [insert, turn])))

/-- Turning a list of slots round commutes with closing a later pair. -/
theorem turn_close_list (v : Vertex e) :
    ∀ (A₁ A : List X) (x y : X) (B : List X) (hxy : e y = (e x).flip)
      (h : v.slots = (A₁ ++ A) ++ x :: y :: B)
      (h₁ : (v.close (A₁ ++ A) x y B h hxy).slots = A₁ ++ (A ++ B))
      (h₀ : v.slots = A₁ ++ (A ++ x :: y :: B))
      (h₂ : (v.turn A₁ (A ++ x :: y :: B) h₀).slots = A ++ x :: y :: (B ++ A₁)),
    ((v.close (A₁ ++ A) x y B h hxy).turn A₁ (A ++ B) h₁).Iso
      ((v.turn A₁ (A ++ x :: y :: B) h₀).close A x y (B ++ A₁) h₂ hxy) := by
  intro A₁
  induction A₁ generalizing v with
  | nil =>
    intro A x y B hxy h h₁ h₀ h₂
    exact Iso.of_eq (by simp [turn, close])
      (by simp [turn, close, SlicedTangle.cupsWord, SlicedTangle.capsWord])
  | cons a A₁ ih =>
    intro A x y B hxy h h₁ h₀ h₂
    have s₁ := turn_close v a (A₁ ++ A) x y B (by simpa using h) hxy
      (by simp [close]) (by simp [turn])
    have s₂ := ih (v.turn [a] ((A₁ ++ A) ++ x :: y :: B) (by simpa using h)) A x y (B ++ [a]) hxy
      (by simp [turn]) (by simp [close]) (by simp [turn]) (by simp [turn])
    have d₁ := turn_turn (v.close (a :: A₁ ++ A) x y B h hxy) [a] A₁ (A ++ B)
      (by simp [close]) (by simp [turn, close])
    have d₂ := turn_turn v [a] A₁ (A ++ x :: y :: B) (by simpa using h₀) (by simp [turn])
    refine (d₁.symm.trans ?_).trans ((d₂.close (A := A) (B := B ++ (a :: A₁))
      (by simp [turn]) (by simp [turn]) hxy).trans (Iso.of_eq rfl rfl))
    refine ((Iso.of_eq (by simp [turn]) (by simp [turn])).trans (s₁.turn
      (A := A₁) (B := A ++ (B ++ [a])) (by simp [close, turn])
      (by simp [close, turn]))).trans (s₂.trans (Iso.of_eq (by simp [close, turn])
        (by simp [close, turn])))

end Vertex

open SlicedTangle in
/-- A crossing of the two strands just below a maximum may be taken out. -/
theorem plainIsotopic_crossing_cap (a : End κ) (o : Bool) :
    PlainIsotopic [a.flip, a] [] [⟨[], .crossing a.flip a o, []⟩, ⟨[], .cap a, []⟩]
      [⟨[], .cap a.flip, []⟩] := by
  have hC : IsPath (Coupon := NoCoupon κ) [a.flip, a]
      [⟨[], .crossing a.flip a o, []⟩, ⟨[], .cap a, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have hcap : IsPath (Coupon := NoCoupon κ) [a.flip, a] [⟨[], .cap a.flip, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have hcup : IsPath (Coupon := NoCoupon κ) [a.flip, a] [⟨[a.flip], .cup a, [a]⟩]
      [a.flip, a, a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have hcp : IsPath (Coupon := NoCoupon κ) [a, a, a.flip] [⟨[a], .cap a, []⟩] [a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h₀ := ((wordIsotopic_cup_crossing (Coupon := NoCoupon κ) a a !o).appendRight hcp).plain
  have hU : PlainIsotopic [a] [a] [⟨[], .cup a, [a]⟩, ⟨[a], .crossing a.flip a o, []⟩,
      ⟨[a], .cap a, []⟩] [] := by
    simp only [Bool.not_not, List.cons_append, List.nil_append] at h₀
    exact h₀.symm.trans (.uncurl a !o)
  have h₁ := ((hU.whisker [a.flip] []).cast (s' := [a.flip, a]) (t' := [a.flip, a]) rfl rfl).symm
    |>.append (PlainIsotopic.refl hcap)
  have h₂ := ((wordIsotopic_comm hcap hC []).symm.appendLeft hcup).plain
  have hz := ((wordIsotopic_cup_cap_left (Coupon := NoCoupon κ) a.flip [] [a]).appendRight
    hC).plain
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.nil_append, List.cons_append,
    List.append_nil, TangleEnd.flip_flip] at h₁ h₂ hz
  exact (h₁.trans (h₂.trans hz)).symm

open SlicedTangle in
/-- The two ways to close a diagram with two ends agree: on the sphere a strand may be taken
round the back. -/
theorem plainIsotopic_close_turn (a : End κ) {w : Word κ} (h : IsPath [] w [a, a.flip]) :
    PlainIsotopic [] [] ([⟨[], .cup a.flip, []⟩] ++ (w.map (Slice.whisker · [a.flip] [a]) ++
      [⟨[], .cap a.flip, [a.flip, a]⟩, ⟨[], .cap a.flip, []⟩])) (w ++ [⟨[], .cap a, []⟩]) := by
  have p₀ : IsPath (Coupon := NoCoupon κ) [] [⟨[], .cup a.flip, []⟩] [a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have p₁ : IsPath [a.flip, a] (w.map (Slice.whisker · [a.flip] [a]))
      [a.flip, a, a.flip, a] := by simpa using h.whisker [a.flip] [a]
  have pC : IsPath (Coupon := NoCoupon κ) [a.flip, a, a.flip, a]
      [⟨[], .cap a.flip, [a.flip, a]⟩, ⟨[], .cap a.flip, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pB : IsPath (Coupon := NoCoupon κ) [a, a.flip, a.flip, a]
      [⟨[a], .crossing a.flip a.flip false, [a]⟩, ⟨[], .crossing a a.flip false, [a.flip, a]⟩]
      [a.flip, a, a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have hpair : ∀ x y : End κ, WordIsotopic (Coupon := NoCoupon κ) [x, y] [x, y]
      [⟨[], .crossing x y true, []⟩, ⟨[], .crossing y x false, []⟩] [] := fun x y =>
    .of_move (Or.inl (Move.crossingPair x y true))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl
  have q₁ := ((hpair a.flip a).whisker [] [a.flip, a]).cast
    (s' := [a.flip, a, a.flip, a]) (t' := [a.flip, a, a.flip, a]) rfl rfl
  have q₂ := (((hpair a.flip a.flip).whisker [a] [a]).cast
    (s' := [a, a.flip, a.flip, a]) (t' := [a, a.flip, a.flip, a]) rfl rfl).appendRight
      (v := [⟨[], .crossing a a.flip false, [a.flip, a]⟩]) (u := [a.flip, a, a.flip, a])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    |>.appendLeft (v := [⟨[], .crossing a.flip a true, [a.flip, a]⟩]) (u := [a.flip, a, a.flip, a])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.nil_append, List.cons_append]
    at q₁ q₂
  have h₁ := (((q₂.trans q₁).symm.appendRight pC).appendLeft (p₀.append p₁)).plain
  -- the strand is carried across the diagram
  have h₂ := ((((canPass a.flip true h).whisker [] [a]).cast (s' := [a.flip, a])
    (t' := [a, a.flip, a.flip, a]) rfl rfl).appendRight (pB.append pC)).appendLeft p₀ |>.plain
  have h₃ := ((wordIsotopic_comm h p₀ []).symm.appendRight (pB.append pC)).plain
  have hwU : IsPath [] (w ++ [⟨[a, a.flip], .cup a.flip, []⟩,
      ⟨[a], .crossing a.flip a.flip false, [a]⟩]) [a, a.flip, a.flip, a] := by
    refine h.append ?_
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pK : IsPath (Coupon := NoCoupon κ) [a.flip, a] [⟨[], .cap a.flip, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pX : IsPath (Coupon := NoCoupon κ) [a, a.flip] [⟨[], .crossing a a.flip false, []⟩]
      [a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have c₁ := (wordIsotopic_comm pK pK []).appendLeft
    (v := w ++ [⟨[a, a.flip], .cup a.flip, []⟩, ⟨[a], .crossing a.flip a.flip false, [a]⟩,
      ⟨[], .crossing a a.flip false, [a.flip, a]⟩]) (u := [])
    (h.append (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]))
  have c₂ := ((wordIsotopic_comm pX pK []).appendRight pK).appendLeft hwU
  have u₁ := ((PlainIsotopic.refl h).append
    (((PlainIsotopic.uncurl a.flip false).whisker [a] []).cast (s' := [a, a.flip])
      (t' := [a, a.flip]) rfl rfl)).append (PlainIsotopic.refl (pX.append pK))
  have u₂ := (PlainIsotopic.refl h).append
    ((plainIsotopic_crossing_cap a.flip false).cast (s' := [a, a.flip]) (by simp) rfl)
  have h₄ := c₁.plain
  have h₅ := c₂.plain
  simp only [passRight, List.map_cons, List.map_nil, List.map_append, List.map_map,
    Function.comp_def,
    Slice.whisker, List.nil_append, List.cons_append, List.append_nil, List.append_assoc,
    TangleEnd.flip_flip] at h₁ h₂ h₃ h₄ h₅ u₁ u₂ ⊢
  rw [show (fun x : Slice κ (NoCoupon κ) => (⟨x.left, x.gen, x.right⟩ : Slice κ
    (NoCoupon κ))) = _root_.id from rfl, List.map_id] at h₃
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans (u₁.trans u₂)))))

namespace Vertex

/-- The two ways to close a vertex with two slots agree. -/
theorem close_two (v : Vertex e) (x y : X) (hxy : e y = (e x).flip) (hyx : e x = (e y).flip)
    (h : v.slots = [] ++ x :: y :: []) (h₁ : v.slots = [x] ++ [y])
    (h₂ : (v.turn [x] [y] h₁).slots = [] ++ y :: x :: []) :
    ((v.turn [x] [y] h₁).close [] y x [] h₂ hyx).Iso (v.close [] x y [] h hxy) := by
  refine ⟨rfl, ?_⟩
  have := plainIsotopic_close_turn (e x) (w := v.word) (by simpa [h, hxy] using v.isPath)
  simpa [turn, close, hxy, SlicedTangle.dualEnds, SlicedTangle.cupsWord, SlicedTangle.capsWord,
    Function.comp_def, SlicedTangle.Slice.whisker] using this

end Vertex

/-- Vertices up to turning and isotopy. -/
instance rotSetoid (e : X → End κ) : Setoid (Vertex e) :=
  ⟨Vertex.Rot, ⟨Vertex.Rot.refl, Vertex.Rot.symm, Vertex.Rot.trans⟩⟩

end Canon.CodeValue
