import Canon.Lemmas.Links2.Proofs.VertexDecoration.VertexLift
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.Lemmas.Topology.TetrahedralGluing.Surgery
import Canon.ThreeDIndex.Moves
import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation

/-!
# 2–3 moves of triangulations and of their gluings

## Main results

* `TuraevViro.GluedTetrahedra.TwoThreeMove.isTwoThreeMove`: a 2–3 move of triangulations is one of
  the gluings of their tetrahedra.
-/

open Equiv

namespace TuraevViro.GluedTetrahedra.TwoThreeMove

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} {g : TetrahedralGluing T.Tet} {g' : TetrahedralGluing T'.Tet}

/-- The labels that the 2–3 move of gluings gives to the vertices of the two old tetrahedra. -/
def oldGluingLabel : Fin 2 → Perm (Fin 4) := ![(finRotate 4)⁻¹, 1]

/-- The labels that the 2–3 move of gluings gives to the vertices of the three new tetrahedra. -/
def newGluingLabel : Fin 3 → Perm (Fin 4) := ![swap 0 3, swap 0 3 * swap 1 3, (finRotate 4)⁻¹]

/-- Permutations that agree except at one point agree there too. -/
theorem perm_eq_of_forall_ne {α : Type*} {P Q : Perm α} {a : α} (h : ∀ v, v ≠ a → P v = Q v) :
    P = Q := by
  ext v
  by_cases hv : v = a
  · subst hv
    by_contra hne
    have h1 := h (P.symm (Q v)) fun e => hne (by rw [← e, P.apply_symm_apply, e])
    rw [P.apply_symm_apply] at h1
    exact hne (by rw [← Q.injective h1.symm, P.apply_symm_apply, Q.injective h1.symm])
  · exact h v hv

/-- Relabelling a gluing relabels its pairings. -/
theorem partner_relabel {τ : Type} (hg : T.HasSamePairings g) (e : T.Tet ≃ τ)
    (π : T.Tet → Perm (Fin 4)) (t : T.Tet) (a : Fin 4) :
    (g.relabel e π).partner (e t, π t a) =
        (e (T.neighbourSide t a).1, π (T.neighbourSide t a).1 (T.neighbourSide t a).2) ∧
      (g.relabel e π).vertexMap (e t, π t a) =
        π (T.neighbourSide t a).1 * T.gluingPerm t a * (π t)⁻¹ := by
  obtain ⟨h1, h2⟩ := Published2.Links.VertexDecoration.partner_eq hg (t, a)
  simp [TetrahedralGluing.relabel, h1, h2]

/-- The pairing of a side of a relabelled gluing, from its map of vertices. -/
theorem partner_relabel_of_eq {τ : Type} (hg : T.HasSamePairings g) (e : T.Tet ≃ τ)
    (π : T.Tet → Perm (Fin 4)) (t : T.Tet) (a : Fin 4) {s : T.Tet}
    (hs : (T.neighbourSide t a).1 = s) {σ : Perm (Fin 4)} (hσ : π s * T.gluingPerm t a = σ * π t) :
    (g.relabel e π).partner (e t, π t a) = (e s, σ (π t a)) ∧
      (g.relabel e π).vertexMap (e t, π t a) = σ := by
  subst hs
  obtain ⟨h1, h2⟩ := partner_relabel hg e π t a
  rw [hσ, mul_inv_cancel_right] at h2
  refine ⟨Prod.ext (by rw [h1]) ?_, h2⟩
  rw [← (g.relabel e π).vertexMap_self, h2]

/-- **A 2–3 move of triangulations is one of their gluings.** -/
theorem isTwoThreeMove (m : TwoThreeMove T T') (hg : T.HasSamePairings g)
    (hg' : T'.HasSamePairings g') : g.IsTwoThreeMove g' := by
  let τ := {t : T.Tet // t ∉ Set.range m.oldTet}
  have hb : Function.Bijective (Sum.elim Subtype.val m.oldTet : τ ⊕ Fin 2 → T.Tet) := by
    refine ⟨Subtype.val_injective.sumElim m.oldTet_injective fun t j h => t.2 ⟨j, h.symm⟩,
      fun t => ?_⟩
    by_cases h : t ∈ Set.range m.oldTet
    · exact h.imp' .inr fun _ h => h
    · exact ⟨.inl ⟨t, h⟩, rfl⟩
  have hb' : Function.Bijective
      (Sum.elim (fun t => (m.keep t).1) m.newTet : τ ⊕ Fin 3 → T'.Tet) := by
    refine ⟨(Subtype.val_injective.comp m.keep.injective).sumElim m.newTet_injective
      fun t k h => (m.keep t).2 ⟨k, h.symm⟩, fun t => ?_⟩
    by_cases h : t ∈ Set.range m.newTet
    · exact h.imp' .inr fun _ h => h
    · exact ⟨.inl (m.keep.symm ⟨t, h⟩), by simp⟩
  let e := (Equiv.ofBijective _ hb).symm
  let e' := (Equiv.ofBijective _ hb').symm
  let π (t : T.Tet) : Perm (Fin 4) :=
    (e t).elim (fun _ => 1) fun j => oldGluingLabel j * m.oldOrder j
  let π' (t : T'.Tet) : Perm (Fin 4) :=
    (e' t).elim (fun _ => 1) fun k => newGluingLabel k * m.newOrder k
  have ho (j : Fin 2) : e (m.oldTet j) = .inr j :=
    (Equiv.ofBijective _ hb).symm_apply_apply (.inr j)
  have hn (k : Fin 3) : e' (m.newTet k) = .inr k :=
    (Equiv.ofBijective _ hb').symm_apply_apply (.inr k)
  have hk (t : τ) : e t = .inl t := (Equiv.ofBijective _ hb).symm_apply_apply (.inl t)
  have hk' (t : τ) : e' (m.keep t) = .inl t := (Equiv.ofBijective _ hb').symm_apply_apply (.inl t)
  have hπ (j : Fin 2) : π (m.oldTet j) = oldGluingLabel j * m.oldOrder j :=
    congrArg (Sum.elim (fun _ => 1) fun j => oldGluingLabel j * m.oldOrder j) (ho j)
  have hπ' (k : Fin 3) : π' (m.newTet k) = newGluingLabel k * m.newOrder k :=
    congrArg (Sum.elim (fun _ => 1) fun k => newGluingLabel k * m.newOrder k) (hn k)
  have h1 : (g.relabel e π).partner (.inr 0, 3) = (.inr 1, 3) ∧
      (g.relabel e π).vertexMap (.inr 0, 3) = 1 := by
    obtain ⟨a, ha⟩ := (π (m.oldTet 0)).surjective 3
    obtain ⟨h2, h3⟩ := m.glue_old a <| by
      rw [hπ, Perm.mul_apply] at ha
      revert ha
      generalize m.oldOrder 0 a = q
      revert q
      decide
    have h := partner_relabel_of_eq hg e π (m.oldTet 0) a h2 (σ := 1) <| by
      refine perm_eq_of_forall_ne (a := a) fun v hv => ?_
      have h5 := h3 v hv
      rw [hπ, hπ, one_mul, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply]
      revert h5
      generalize m.oldOrder 0 v = q, m.oldOrder 1 _ = r
      revert q r
      decide
    rwa [ha, ho, ho] at h
  refine ⟨τ, g.relabel e π, g'.relabel e' π', ⟨h1.1, h1.2, fun k l hkl => ?_, ?_⟩,
    g.isIso_relabel e π, g'.isIso_relabel e' π'⟩
  · obtain ⟨a, ha⟩ := (π' (m.newTet k)).surjective l.castSucc
    obtain ⟨h2, h3⟩ := m.glue_new k l hkl a <| by
      rw [hπ', Perm.mul_apply] at ha
      revert ha
      generalize m.newOrder k a = q
      revert k l q
      decide
    have h := partner_relabel_of_eq hg' e' π' (m.newTet k) a h2
      (σ := swap k.castSucc l.castSucc) <| by
      refine perm_eq_of_forall_ne (a := a) fun v hv => ?_
      have h5 := h3 v hv
      rw [hπ', hπ', Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply]
      have hd : ∀ (k l : Fin 3) (q r : Fin 4), k ≠ l →
          (missedNew l).succAbove r = (missedNew k).succAbove q →
            newGluingLabel l r = swap k.castSucc l.castSucc (newGluingLabel k q) := by decide
      exact hd k l _ _ hkl h5
    rwa [ha, hn, hn, swap_apply_right] at h
  · -- the side after the move of a side that is not one of the two shared ones
    have hc (t : T.Tet) (a : Fin 4) (h : (e t).isRight → π t a ≠ 3) :
        ∃ x' φ, SidesCorrespond m.oldTet m.newTet m.keep m.oldOrder m.newOrder (t, a) x' φ ∧
          TetrahedralGluing.move23Face (e t, π t a) =
            ((e' x'.1, π' x'.1 x'.2), π' x'.1 * φ * (π t)⁻¹) := by
      obtain ⟨t₀ | j, rfl⟩ := hb.surjective t
      · have h1 : π t₀ = 1 :=
          congrArg (Sum.elim (fun _ => 1) fun j => oldGluingLabel j * m.oldOrder j) (hk t₀)
        have h2 : π' (m.keep t₀) = 1 :=
          congrArg (Sum.elim (fun _ => 1) fun k => newGluingLabel k * m.newOrder k) (hk' t₀)
        refine ⟨(m.keep t₀, a), 1, .inl ⟨t₀.2, rfl, rfl⟩, ?_⟩
        change TetrahedralGluing.move23Face (e t₀, π t₀ a) =
          ((e' (m.keep t₀), π' (m.keep t₀) a), π' (m.keep t₀) * 1 * (π t₀)⁻¹)
        rw [hk, hk', h1, h2]
        rfl
      · change ∃ x' φ, SidesCorrespond m.oldTet m.newTet m.keep m.oldOrder m.newOrder
          (m.oldTet j, a) x' φ ∧ TetrahedralGluing.move23Face (e (m.oldTet j), π (m.oldTet j) a) =
            ((e' x'.1, π' x'.1 x'.2), π' x'.1 * φ * (π (m.oldTet j))⁻¹)
        replace h : π (m.oldTet j) a ≠ 3 := h (by
          change (e (m.oldTet j)).isRight
          rw [ho]
          rfl)
        obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.2 h
        let σ : Perm (Fin 4) := if j = 0 then 1 else swap k.castSucc 3
        refine ⟨(m.newTet k, (π' (m.newTet k))⁻¹ (σ k.castSucc)),
          (π' (m.newTet k))⁻¹ * σ * π (m.oldTet j), .inr ⟨j, k, rfl, ?_, rfl, ?_, ?_, ?_⟩, ?_⟩
        · have hd : ∀ (j : Fin 2) (k : Fin 3) (q : Fin 4), k.castSucc = oldGluingLabel j q →
              (missedOld j).succAbove q = missedNew k := by decide
          rw [hπ] at hk
          exact hd j k _ hk
        · have hd : ∀ (j : Fin 2) (k : Fin 3) (q : Fin 4), newGluingLabel k q =
              (if j = 0 then 1 else swap k.castSucc 3 : Perm (Fin 4)) k.castSucc →
                (missedNew k).succAbove q = missedOld j := by decide
          refine hd j k _ ?_
          rw [← Perm.mul_apply, ← hπ']
          exact (π' (m.newTet k)).apply_symm_apply _
        · simp [hk]
        · have hd : ∀ (j : Fin 2) (k : Fin 3) (q r : Fin 4), oldGluingLabel j q ≠ k.castSucc →
              newGluingLabel k r =
                (if j = 0 then 1 else swap k.castSucc 3 : Perm (Fin 4)) (oldGluingLabel j q) →
                  (missedNew k).succAbove r = (missedOld j).succAbove q := by decide
          intro v hv
          refine hd j k _ _ (fun h => hv ?_) ?_
          · rw [hk, ← Perm.mul_apply, ← hπ] at h
            exact (π _).injective h
          · rw [← Perm.mul_apply, ← hπ', ← Perm.mul_apply (oldGluingLabel j), ← hπ]
            exact (π' (m.newTet k)).apply_symm_apply _
        · rw [ho, ← hk, hn, mul_assoc _ σ, mul_inv_cancel_left, mul_inv_cancel_right]
          refine Eq.trans ?_ (congrArg (fun q => (((.inr k : τ ⊕ Fin 3), q), σ))
            ((π' (m.newTet k)).apply_symm_apply (σ k.castSucc)).symm)
          fin_cases j <;> fin_cases k <;> rfl
    intro f hf
    obtain ⟨t, ht⟩ := e.surjective f.1
    obtain ⟨a, ha⟩ := (π t).surjective f.2
    obtain rfl : f = (e t, π t a) := Prod.ext ht.symm ha.symm
    obtain ⟨x, φ, hx, hx'⟩ := hc t a hf
    have hs : ((g.relabel e π).partner (e t, π t a)).1.isRight →
        ((g.relabel e π).partner (e t, π t a)).2 ≠ 3 := by
      intro h2 h3
      have h4 := (g.relabel e π).partner_partner (e t, π t a)
      generalize (g.relabel e π).partner (e t, π t a) = f at h2 h3 h4
      obtain ⟨_ | j, b⟩ := f
      · simp at h2
      · obtain rfl : b = 3 := h3
        have h5 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
        obtain rfl | rfl := h5 j
        · rw [h1.1] at h4
          exact hf (h4 ▸ rfl) (congrArg Prod.snd h4).symm
        · rw [← h1.1, TetrahedralGluing.partner_partner] at h4
          exact hf (h4 ▸ rfl) (congrArg Prod.snd h4).symm
    obtain ⟨hp, hv⟩ := partner_relabel hg e π t a
    rw [hp] at hs ⊢
    obtain ⟨y, ψ, hy, hy'⟩ := hc _ _ hs
    obtain ⟨h2, h3⟩ := m.glue_outer _ _ _ hx _ _ hy
    obtain ⟨hp', hv'⟩ := partner_relabel hg' e' π' x.1 x.2
    rw [hx', hy', hp', hv', hv, h2, h3]
    exact ⟨rfl, by group⟩

end TuraevViro.GluedTetrahedra.TwoThreeMove
