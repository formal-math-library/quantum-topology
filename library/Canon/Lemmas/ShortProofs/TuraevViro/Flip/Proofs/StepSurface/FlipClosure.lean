/-
The closure of a surface complex with a diagonal exchanged.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.Models

/-!
# The closure with a diagonal exchanged

Exchanging the diagonal of a quadrilateral of a surface complex closed by discs, with the new
triangles oriented along the old rim, gives a complex closed by discs with the same sides.

## Main results

* `exists_flipClosure`: the closure.
-/

open PreAbstractSimplicialComplex TuraevViro TuraevViro.Surfaces TuraevViro.Excision Function

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {n : ℕ} {K K' : PreAbstractSimplicialComplex (Fin n)} {P P' : Set (Fin 3 → Fin n)}
  {a b c d : Fin n}

/-- **The closure with the diagonal exchanged.** -/
theorem exists_flipClosure {ι : Type} {v : ι → Fin n} (hP : IsTriangleOrder K P)
    (hP' : IsTriangleOrder K' P') (S : DiscClosure K P v)
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (habc : ![a, b, c] ∈ P) (hbad : ![b, a, d] ∈ P) (hadc : ![a, d, c] ∈ P')
    (hbcd : ![b, c, d] ∈ P') (hcd : {c, d} ∉ K.faces)
    (hfaces : ∀ s, s ∈ K'.faces ↔ (s ∈ K.faces ∧ ¬{a, b} ⊆ s) ∨
      s.Nonempty ∧ (s ⊆ {a, c, d} ∨ s ⊆ {b, c, d}))
    (hsingle : ∀ x, {x} ∈ K.faces)
    (hedge : ∀ f ∈ K.faces, {a, b} ⊆ f → f ⊆ {a, b, c} ∨ f ⊆ {a, b, d})
    (hkept : ∀ x y z, {x, y, z} ∈ K.faces → ¬{a, b} ⊆ ({x, y, z} : Finset (Fin n)) →
      (![x, y, z] ∈ P ↔ ![x, y, z] ∈ P')) :
    ∃ S' : DiscClosure K' P' v, ∀ j,
      (StringNet.walk S.toMap (S.base.1 (Sum.inr j))).map (fun x => (x.1.1, x.1.2)) =
        (StringNet.walk S'.toMap (S'.base.1 (Sum.inr j))).map fun x => (x.1.1, x.1.2) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
  have hQ : ({a, b, c, d} : Finset (Fin n)).card = 4 :=
    Finset.card_eq_four.2 ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, rfl⟩
  let ε : Fin 4 → Fin n := ({a, b, c, d} : Finset (Fin n)).orderEmbOfFin hQ
  have hεm : StrictMono ε := (Finset.orderEmbOfFin _ hQ).strictMono
  have hεmem : ∀ x ∈ ({a, b, c, d} : Finset (Fin n)), ∃ i, ε i = x := fun x hx => by
    have : x ∈ Set.range ε := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  obtain ⟨ia, hia⟩ := hεmem a (by simp)
  obtain ⟨ib, hib⟩ := hεmem b (by simp)
  obtain ⟨ic, hic⟩ := hεmem c (by simp)
  obtain ⟨id', hid⟩ := hεmem d (by simp)
  have hinj : Injective ![ia, ib, ic, id'] := fun i j he => by
    have he' := congrArg ε he
    fin_cases i <;> fin_cases j <;>
      simp [hia, hib, hic, hid, h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm,
        h5.symm, h6.symm] at he' ⊢
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  have hσ : ε (σ 0) = a ∧ ε (σ 1) = b ∧ ε (σ 2) = c ∧ ε (σ 3) = d := ⟨hia, hib, hic, hid⟩
  obtain ⟨ea, eb, ec, ed⟩ := hσ
  have hab' : ({a, b} : Finset (Fin n)) ∉ K'.faces := fun h => by
    rcases (hfaces _).1 h with ⟨-, h⟩ | ⟨-, h | h⟩
    · exact h subset_rfl
    · have := h (show b ∈ ({a, b} : Finset (Fin n)) by simp)
      simp [h1.symm, h4, h5] at this
    · have := h (show a ∈ ({a, b} : Finset (Fin n)) by simp)
      simp [h1, h2, h3] at this
  -- a simplex in four places
  have hpull : ∀ s : Finset (Fin n), (s ⊆ {a, b, c, d}) → ∃ u : Finset (Fin 4), u.image ε = s :=
    fun s hs => ⟨Finset.univ.filter fun i => ε i ∈ s, Finset.ext fun x => by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hx => ?_⟩
      obtain ⟨i, e⟩ := hεmem x (hs hx)
      exact ⟨i, e ▸ hx, e⟩⟩
  have hin : ∀ s ∈ K.faces, {a, b} ⊆ s → s ⊆ {a, b, c, d} := fun s hs hab x hx => by
    rcases hedge s hs hab with h | h <;> (have := h hx; simp at this ⊢; tauto)
  have key : ∀ w : Finset (Fin 4), w.Nonempty → w ∉ modelFaces squareOrderings →
      ({2, 3} : Finset (Fin 4)) ⊆ w := by decide
  refine exists_partClosure (σ := σ) (σ' := crossPerm.trans σ) (τ := id) (φ := id) hP hP' S
    isPartModel_square isPartModel_square isModelSwap_cross hεm hεm strictMono_id strictMono_id
    (fun _ => rfl) (fun _ => rfl) (fun k _ => ⟨k, rfl⟩) hsingle (fun x => (hfaces _).2
      (Or.inl ⟨hsingle x, fun h => by
        have ha := h (Finset.mem_insert_self a {b})
        have hb := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        rw [Finset.mem_singleton] at ha hb
        exact h1 (ha.trans hb.symm)⟩)) (fun _ => rfl) (fun q hq => ?_) (fun w hw hwF hf => ?_)
    (fun q hq => ?_) (fun w hw hwF hf => ?_) (fun s hs hnot => ?_) (fun t ht hnot => ?_)
    fun x y z hf hnot => hkept x y z hf fun hab => ?_
  · simp only [squareOrderings, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [ea, eb, ec, ed]
    exacts [habc, hP.rotate _ _ _ habc, hP.rotate _ _ _ (hP.rotate _ _ _ habc), hbad,
      hP.rotate _ _ _ hbad, hP.rotate _ _ _ (hP.rotate _ _ _ hbad)]
  · refine hcd ((K.isRelLowerSet_faces hf).2 ?_ (Finset.insert_nonempty _ _))
    simpa [ec, ed] using Finset.image_subset_image (f := ε ∘ σ) (key w hw hwF)
  · have e0 : ε ((crossPerm.trans σ) 0) = c := ec
    have e1 : ε ((crossPerm.trans σ) 1) = d := ed
    have e2 : ε ((crossPerm.trans σ) 2) = b := eb
    have e3 : ε ((crossPerm.trans σ) 3) = a := ea
    have hc1 := hP'.rotate _ _ _ hbcd
    have hd1 := hP'.rotate _ _ _ hadc
    simp only [squareOrderings, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [e0, e1, e2, e3]
    exacts [hc1, hP'.rotate _ _ _ hc1, hbcd, hd1, hP'.rotate _ _ _ hd1, hadc]
  · refine hab' ((K'.isRelLowerSet_faces hf).2 ?_ (Finset.insert_nonempty _ _))
    have e2 : ε ((crossPerm.trans σ) 2) = b := eb
    have e3 : ε ((crossPerm.trans σ) 3) = a := ea
    rw [Finset.pair_comm]
    have := Finset.image_subset_image (f := ε ∘ crossPerm.trans σ) (key w hw hwF)
    simpa [-Equiv.trans_apply, -Equiv.coe_trans, e2, e3] using this
  · refine hpull s (hin s hs ?_)
    by_contra h
    exact hnot s ((hfaces s).2 (Or.inl ⟨hs, h⟩)) Finset.image_id
  · refine hpull t fun x hx => ?_
    rw [Finset.image_id] at hnot
    rcases (hfaces t).1 ht with ⟨h, -⟩ | ⟨-, h | h⟩
    · exact absurd h hnot
    all_goals (have := h hx; simp at this ⊢; tauto)
  · obtain ⟨u, hu⟩ := hpull {x, y, z} (hin _ hf hab)
    exact hnot u hu

end ShortProofs.TuraevViroExtended
