/-
The state of a regluing.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.PairingState
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RimParity

/-!
# The state of a regluing

Along an edge the points of the two layers are ordered by their slots, in the same way from both
ends, in both faces of a tetrahedron and on both sides of a face.  So a state with as many
crossings on every edge has one crossing for each of them, and when the chords do not cross, the
pairing gives the arcs of a state.  A chord with both ends on one edge of its face makes that
state not closed or not open.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.exists_state`: the state of a regluing.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming.Regluing

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
  {u : τ → Fin 4 → ZMod 2} (R : N.Regluing u)

variable [Finite τ]

/-- A state with as many crossings on every edge as there are points of the layers has one
crossing for each of them, with its number. -/
theorem exists_crossing_equiv (hu : IsVertexColour g x u) {M : ℕ} (Q : State g M)
    (hQ : ∀ C : Column τ, Q.switchCount C.edge.1.1 C.edge.1.2.1 C.edge.1.2.2 =
      Nat.card {n : R.Node // R.InColumn C n}) :
    ∃ E : R.Node ≃ Q.Crossing, ∀ (C : Column τ) (n : R.Node), R.InColumn C n →
      (E n).tetrahedron = C.edge.1.1 ∧ (E n).face = C.face ∧
        (E n).OnEdge C.edge.1.2.1 C.edge.1.2.2 ∧
          (E n).switchIndex C.edge.1.2.1 C.edge.1.2.2 = R.rank C n := by
  have := R.finite_node
  have h : ∀ n : R.Node, ∃ φ : Q.Crossing, φ.tetrahedron = n.1.2.tetrahedron ∧
      φ.face = n.1.2.face ∧ φ.OnEdge n.1.2.corner n.1.2.far ∧
      φ.switchIndex n.1.2.corner n.1.2.far = R.rank (flagColumn n.1.2) n := fun n =>
    Q.exists_crossing n.1.2.tetrahedron n.1.2.corner_ne_far n.1.2.face_ne_corner
      n.1.2.face_ne_far ((R.rank_lt (Or.inl rfl)).trans_eq (hQ (flagColumn n.1.2)).symm)
  choose E ht hf ho hi using h
  have hspec : ∀ (C : Column τ) (n : R.Node), R.InColumn C n →
      (E n).tetrahedron = C.edge.1.1 ∧ (E n).face = C.face ∧
        (E n).OnEdge C.edge.1.2.1 C.edge.1.2.2 ∧
          (E n).switchIndex C.edge.1.2.1 C.edge.1.2.2 = R.rank C n := by
    intro C n hC
    rcases hC with rfl | hC
    · exact ⟨ht n, hf n, ho n, hi n⟩
    · obtain rfl : C = (flagColumn n.1.2).reverse := by rw [hC]; rfl
      have h₁ := (ho n).switchIndex_reverse
      have h₂ := R.rank_reverse hu (C := flagColumn n.1.2) (n := n) (Or.inl rfl)
      have h₃ := hQ (flagColumn n.1.2)
      rw [ht n] at h₁
      exact ⟨ht n, hf n, (ho n).symm, by
        change (E n).switchIndex n.1.2.far n.1.2.corner = _
        change Q.switchCount n.1.2.tetrahedron n.1.2.corner n.1.2.far = _ at h₃
        have := hi n
        omega⟩
  refine ⟨Equiv.ofBijective E ⟨fun n n' e => ?_, fun φ => ?_⟩, hspec⟩
  · have hC : R.InColumn (flagColumn n.1.2) n' := by
      have h' := ho n'
      rw [← e] at h'
      have e₁ : n'.1.2.tetrahedron = n.1.2.tetrahedron := (ht n').symm.trans (e ▸ ht n)
      have e₂ : n'.1.2.face = n.1.2.face := (hf n').symm.trans (e ▸ hf n)
      rcases (ho n).edge_eq h' with ⟨e₃, e₄⟩ | ⟨e₃, e₄⟩
      · exact Or.inl (Column.ext (Subtype.ext (Prod.ext e₁ (Prod.ext e₃ e₄))) e₂)
      · exact Or.inr (Column.ext (Subtype.ext (Prod.ext e₁ (Prod.ext e₃ e₄))) e₂)
    have hr : R.rank (flagColumn n.1.2) n = R.rank (flagColumn n.1.2) n' :=
      (hi n).symm.trans (e ▸ (hspec _ n' hC).2.2.2)
    rcases lt_trichotomy (R.slotIn (flagColumn n.1.2) n) (R.slotIn (flagColumn n.1.2) n')
      with h | h | h
    · exact absurd hr ((R.rank_lt_iff (Or.inl rfl) hC).2 h).ne
    · exact R.eq_of_slotIn hu (Or.inl rfl) hC h
    · exact absurd hr ((R.rank_lt_iff hC (Or.inl rfl)).2 h).ne'
  · obtain ⟨p, q, hpq⟩ := φ.exists_onEdge
    let C : Column τ :=
      ⟨⟨(φ.tetrahedron, p, q), hpq.1⟩, φ.face, hpq.face_ne.1, hpq.face_ne.2⟩
    let r : {n : R.Node // R.InColumn C n} → Fin (Nat.card {n : R.Node // R.InColumn C n}) :=
      fun n => ⟨R.rank C n.1, R.rank_lt n.2⟩
    have hr : Function.Injective r := fun a b e => by
      have e' : R.rank C a.1 = R.rank C b.1 := congrArg Fin.val e
      rcases lt_trichotomy (R.slotIn C a.1) (R.slotIn C b.1) with h | h | h
      · exact absurd e' ((R.rank_lt_iff a.2 b.2).2 h).ne
      · exact Subtype.ext (R.eq_of_slotIn hu a.2 b.2 h)
      · exact absurd e' ((R.rank_lt_iff b.2 a.2).2 h).ne'
    obtain ⟨⟨n, hn⟩, e⟩ := ((Nat.bijective_iff_injective_and_card r).2 ⟨hr, by simp⟩).2
      ⟨φ.switchIndex p q, hpq.switchIndex_lt.trans_eq (hQ C)⟩
    obtain ⟨h1, h2, h3, h4⟩ := hspec C n hn
    exact ⟨n, h3.eq_of_switchIndex hpq h1 h2 (h4.trans (congrArg Fin.val e))⟩

omit [Finite τ] in
/-- The crossing of a point in the other face. -/
theorem crossing_sidePerm (hu : IsVertexColour g x u) {M : ℕ} (Q : State g M)
    (E : R.Node ≃ Q.Crossing)
    (hE : ∀ (C : Column τ) (n : R.Node), R.InColumn C n →
      (E n).tetrahedron = C.edge.1.1 ∧ (E n).face = C.face ∧
        (E n).OnEdge C.edge.1.2.1 C.edge.1.2.2 ∧
          (E n).switchIndex C.edge.1.2.1 C.edge.1.2.2 = R.rank C n) (n : R.Node) :
    (E n).sideFlip = E (R.sidePerm n) := by
  obtain ⟨t₁, f₁, o₁, i₁⟩ := hE (flagColumn n.1.2) n (Or.inl rfl)
  obtain ⟨h₁, -⟩ := R.inColumn_sidePerm hu (C := flagColumn n.1.2) (n := n) (Or.inl rfl)
  obtain ⟨t₂, f₂, o₂, i₂⟩ := hE _ _ h₁
  have hC : (flagColumn n.1.2).side.side = flagColumn n.1.2 :=
    Column.ext rfl ((by decide : ∀ a p q : Fin 4, p ≠ q → a ≠ p → a ≠ q →
      fourthCorner (fourthCorner a p q) p q = a) _ _ _ n.1.2.corner_ne_far
      n.1.2.face_ne_corner n.1.2.face_ne_far)
  have hπ : ∀ k, R.sidePerm (R.sidePerm k) = k := fun k => R.sidePerm.symm_apply_apply k
  have hr : R.rank (flagColumn n.1.2).side (R.sidePerm n) = R.rank (flagColumn n.1.2) n :=
    R.rank_map (C := flagColumn n.1.2) (C' := (flagColumn n.1.2).side) R.sidePerm hπ
      (fun k hk => R.inColumn_sidePerm hu hk)
      (fun k hk => by
        have h := R.inColumn_sidePerm hu hk
        rwa [hC] at h) (Or.inl rfl)
  refine o₁.sideFlip.1.eq_of_switchIndex o₂ (t₁.trans t₂.symm) ?_
    ((o₁.sideFlip.2.trans i₁).trans (hr.symm.trans i₂.symm))
  rw [f₂]
  have hne := (E n).sideFlip_face_ne
  rw [f₁] at hne
  have hpq := o₁.sideFlip.1.face_ne
  exact (by decide : ∀ a p q d : Fin 4, d ≠ a → d ≠ p → d ≠ q → a ≠ p → a ≠ q → p ≠ q →
    d = fourthCorner a p q) _ _ _ _ hne hpq.1 hpq.2 n.1.2.face_ne_corner n.1.2.face_ne_far
    n.1.2.corner_ne_far

omit [Finite τ] in
/-- The crossing of a point in the other tetrahedron. -/
theorem crossing_sheetPerm (hu : IsVertexColour g x u) {M : ℕ} (Q : State g M)
    (E : R.Node ≃ Q.Crossing)
    (hE : ∀ (C : Column τ) (n : R.Node), R.InColumn C n →
      (E n).tetrahedron = C.edge.1.1 ∧ (E n).face = C.face ∧
        (E n).OnEdge C.edge.1.2.1 C.edge.1.2.2 ∧
          (E n).switchIndex C.edge.1.2.1 C.edge.1.2.2 = R.rank C n) (n : R.Node) :
    (E n).sheetFlip = E (R.sheetPerm n) := by
  obtain ⟨t₁, f₁, o₁, i₁⟩ := hE (flagColumn n.1.2) n (Or.inl rfl)
  obtain ⟨h₁, -⟩ := R.inColumn_sheetPerm hu (C := flagColumn n.1.2) (n := n) (Or.inl rfl)
  obtain ⟨t₂, f₂, o₂, i₂⟩ := hE _ _ h₁
  obtain ⟨o₃, i₃⟩ := o₁.sheetFlip
  have hfa : ((E n).tetrahedron, (E n).face) = (n.1.2.tetrahedron, n.1.2.face) :=
    Prod.ext t₁ f₁
  rw [hfa] at o₃ i₃
  have hC : ((flagColumn n.1.2).sheet g).sheet g = flagColumn n.1.2 := by
    refine Column.ext (Subtype.ext ?_) ?_ <;>
      simp [Column.sheet, flagColumn, CellFlag.edge, g.partner_partner, g.vertexMap_partner]
  have hπ : ∀ k, R.sheetPerm (R.sheetPerm k) = k := fun k => R.sheetPerm.symm_apply_apply k
  have hr : R.rank ((flagColumn n.1.2).sheet g) (R.sheetPerm n) = R.rank (flagColumn n.1.2) n :=
    R.rank_map (C := flagColumn n.1.2) (C' := (flagColumn n.1.2).sheet g) R.sheetPerm hπ
      (fun k hk => R.inColumn_sheetPerm hu hk)
      (fun k hk => by
        have h := R.inColumn_sheetPerm hu hk
        rwa [hC] at h) (Or.inl rfl)
  exact o₃.eq_of_switchIndex o₂ ((congrArg (fun p => (g.partner p).1) hfa).trans t₂.symm)
    ((congrArg (fun p => (g.partner p).2) hfa).trans f₂.symm)
    ((i₃.trans i₁).trans (hr.symm.trans i₂.symm))

/-- **The state of a regluing** whose chords do not cross: its crossings are the points of the
layers, and it is not closed and open when a chord has both ends on one edge. -/
theorem exists_state (hu : IsVertexColour g x u) {e : Perm R.Node} (he : R.IsPairing e)
    {m : OrientedEdge τ → ℕ} {σ : τ → Fin 4 → ZMod 2}
    (hm : ∀ C : Column τ, Nat.card {n : R.Node // R.InColumn C n} = m C.edge)
    (hrev : ∀ o, m o.reverse = m o)
    (hparity : ∀ o : OrientedEdge τ, σ o.1.1 o.1.2.1 + σ o.1.1 o.1.2.2 = m o)
    (hmap : ∀ (f : τ × Fin 4) (o o' : OrientedEdge τ), o.1.1 = f.1 → f.2 ≠ o.1.2.1 →
      f.2 ≠ o.1.2.2 →
      o'.1 = ((g.partner f).1, g.vertexMap f o.1.2.1, g.vertexMap f o.1.2.2) → m o' = m o)
    (hσ : ∀ f b, b ≠ f.2 → σ (g.partner f).1 (g.vertexMap f b) = σ f.1 b)
    (hsep : ∀ (n k : R.Node), k.1.2.tetrahedron = n.1.2.tetrahedron →
      k.1.2.face = n.1.2.face → k ≠ n → k ≠ e n →
      ∀ β : Fin 4 → ZMod 2, (∀ C : Column τ, C.edge.1.1 = n.1.2.tetrahedron →
        C.face = n.1.2.face →
        β C.edge.1.2.1 + β C.edge.1.2.2 = R.endsBelow e n C (3 * edgeCount x C.edge)) →
      β k.1.2.corner + R.endsBelow e n (flagColumn k.1.2) (R.slot k) =
        β (e k).1.2.corner + R.endsBelow e n (flagColumn (e k).1.2) (R.slot (e k))) :
    ∃ (M : ℕ) (Q : State g M) (E : R.Node ≃ Q.Crossing),
      (∀ n, (E n).tetrahedron = n.1.2.tetrahedron ∧ (E n).face = n.1.2.face) ∧
      (∀ n, Q.sidePerm (E n) = E (R.sidePerm n)) ∧
      (∀ n, Q.sheetPerm (E n) = E (R.sheetPerm n)) ∧
      (∀ n, Q.endPerm (E n) = E (e n)) ∧
      ((∃ n, R.InColumn (flagColumn n.1.2) (e n)) → ¬(Q.IsClosed ∧ Q.IsOpen)) := by
  classical
  have := Fintype.ofFinite τ
  obtain ⟨Q₀, hQ₀, -⟩ := exists_gridState (M := ∑ o : OrientedEdge τ, m o) hrev hparity
    (fun o => (Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) (Finset.mem_univ o)).trans
      (by omega)) hmap hσ
  obtain ⟨E₀, hE₀⟩ := R.exists_crossing_equiv hu Q₀ fun C => (hQ₀ C.edge).1.trans (hm C).symm
  have hplace : ∀ n, (E₀ n).tetrahedron = n.1.2.tetrahedron ∧ (E₀ n).face = n.1.2.face :=
    fun n => ⟨(hE₀ _ n (Or.inl rfl)).1, (hE₀ _ n (Or.inl rfl)).2.1⟩
  have hside₀ := R.crossing_sidePerm hu Q₀ E₀ hE₀
  have hsheet₀ := R.crossing_sheetPerm hu Q₀ E₀ hE₀
  let e₀ : Q₀.Crossing → Q₀.Crossing := fun φ => E₀ (e (E₀.symm φ))
  have he₀ : ∀ n, e₀ (E₀ n) = E₀ (e n) := fun n => by simp [e₀]
  have hface : ∀ φ, (e₀ φ).tetrahedron = φ.tetrahedron ∧ (e₀ φ).face = φ.face := fun φ => by
    obtain ⟨n, rfl⟩ := E₀.surjective φ
    rw [he₀, (hplace _).1, (hplace _).2, (hplace _).1, (hplace _).2]
    exact he.face_eq R n
  obtain ⟨Q, E₁, -, hdata, hsheet, hend⟩ := exists_pairingState (R := Q₀) (e := e₀)
    (fun φ => by simp [e₀, he.invol])
    (fun φ h => he.ne (E₀.symm φ) (E₀.injective (h.trans (E₀.apply_symm_apply φ).symm)))
    hface
    (fun φ ψ ht hf h1 h2 => by
      obtain ⟨n, rfl⟩ := E₀.surjective φ
      obtain ⟨k, rfl⟩ := E₀.surjective ψ
      simp only [he₀] at h2 ⊢
      rw [(hplace _).1, (hplace _).1] at ht
      rw [(hplace _).2, (hplace _).2] at hf
      have hkn : k ≠ n := fun h => h1 (congrArg E₀ h)
      have hke : k ≠ e n := fun h => h2 (congrArg E₀ h)
      have hf' : ∀ {j : R.Node}, j.1.2.tetrahedron = n.1.2.tetrahedron →
          j.1.2.face = n.1.2.face → ((E₀ j).tetrahedron, (E₀ j).face) =
            (n.1.2.tetrahedron, n.1.2.face) := fun a b =>
        Prod.ext ((hplace _).1.trans a) ((hplace _).2.trans b)
      rw [(hplace n).2]
      exact State.Crossing.sameSide_keys (hf' rfl rfl)
        (hf' (he.face_eq R n).1 (he.face_eq R n).2) (hf' ht hf)
        (hf' ((he.face_eq R k).1.trans ht) ((he.face_eq R k).2.trans hf))
        h1 h2 (fun h => hke (by rw [← E₀.injective h, he.invol]))
        (fun h => hkn (e.injective (E₀.injective h)))
        (R.sameSide_rimPlace hu Q₀ E₀ hE₀ he ht hf hkn hke (hsep n k ht hf hkn hke)))
    (fun φ => by
      obtain ⟨n, rfl⟩ := E₀.surjective φ
      rw [hsheet₀, he₀, he₀, hsheet₀, he.sheet])
  refine ⟨_, Q, E₀.trans E₁, fun n => ⟨(hdata _).1.trans (hplace n).1,
    (hdata _).2.1.trans (hplace n).2⟩, fun n => ?_, fun n => ?_, fun n => ?_, ?_⟩
  · show (E₁ (E₀ n)).sideFlip = E₁ (E₀ (R.sidePerm n))
    rw [← hside₀]
    refine (State.Crossing.eq_sideFlip ?_ ?_ ?_ ?_).symm
    · rw [(hdata _).1, (hdata _).1]
      rfl
    · rw [(hdata _).2.2.1, (hdata _).2.2.1]
      rfl
    · rw [(hdata _).2.2.2, (hdata _).2.2.2]
      rfl
    · rw [(hdata _).2.1, (hdata _).2.1]
      exact (E₀ n).sideFlip_face_ne
  · show (E₁ (E₀ n)).sheetFlip = E₁ (E₀ (R.sheetPerm n))
    rw [hsheet, hsheet₀]
  · show (E₁ (E₀ n)).endFlip = E₁ (E₀ (e n))
    rw [hend, he₀]
  · rintro ⟨n, hn⟩ ⟨hc, ho⟩
    obtain ⟨-, -, o₁, -⟩ := hE₀ (flagColumn n.1.2) n (Or.inl rfl)
    obtain ⟨-, -, o₂, -⟩ := hE₀ _ _ hn
    have hcarry : ∀ {k : Q₀.Crossing} {p q}, k.OnEdge p q → (E₁ k).OnEdge p q := fun {k p q} h =>
      ⟨h.1, (hdata k).2.2.1 ▸ h.2.1, (hdata k).2.2.2 ▸ h.2.2⟩
    exact State.hasNoReturn_of_isClosed_of_isOpen hc ho _ _ _ (hcarry o₁)
      (by rw [hend, he₀]; exact hcarry o₂)

end NormalSurfaces.Haken.Naming.Regluing
