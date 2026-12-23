import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.LocalModel
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareCoherence
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.Soundness

/-!
# The squares of the cube of resolutions are coherent

On a planar diagram the edges of the cube of resolutions, with the right pair rule on ladybug
squares, form coherent coloured steps: each square pairs its paths one to one, and the pairings
round each hexagon compose to the identity.
-/

namespace Canon

namespace LinkHomology

open UnorientedDiagram SquareModel

/-- The edges of the cube of resolutions on generators, with the right pair rule across ladybug
squares. -/
def khovanovSteps (D : UnorientedDiagram) :
    ColouredSteps (Fin D.numCrossings) (KhovanovGenerator D) where
  colours g := g.state
  Step a g h := a ∉ g.state ∧ h.state = insert a g.state ∧
    KhovanovGenerator.edgeCoeff (0 : ℤ) 0 a g h ≠ 0
  pairs a b h k := IsLadybug D (h.state.erase a) a b →
    h.label (D.circleThrough h.state (a, 0)) = k.label (D.circleThrough k.state (a, 0)) ∧
      h.label (D.circleThrough h.state (a, 2)) = k.label (D.circleThrough k.state (a, 2))
  colours_step h := ⟨h.1, h.2.1⟩

namespace LocalModel

variable {D : UnorientedDiagram} {B : Finset (Fin D.numCrossings)} (M : LocalModel D B)
  {T : Finset (Fin M.code.numCrossings)} {i j : Fin M.code.numCrossings}
  {g h y k : KhovanovGenerator D}

variable {M}

theorem step_iff (hg : g.state = M.state T) :
    (khovanovSteps D).Step (M.emb i) g h ↔ h.state = M.state (insert i T) ∧
      IsSlotStep M.code T i (M.restrict g) (M.restrict h) ∧ M.AgreeOutside g h := by
  refine ⟨fun ⟨hi, hh, hc⟩ => ?_, fun ⟨hh, hs, ho⟩ => ?_⟩
  · rw [hg, M.mem_state] at hi
    rw [hg, ← M.state_insert] at hh
    exact ⟨hh, (edgeCoeff_ne_zero_iff hi hg hh).1 hc⟩
  · exact ⟨by rw [hg, M.mem_state]; exact hs.notMem, by rw [hg, ← M.state_insert, hh],
      (edgeCoeff_ne_zero_iff hs.notMem hg hh).2 ⟨hs, ho⟩⟩

theorem pairs_iff (hij : i ≠ j) (hi : i ∉ T) (hj : j ∉ T) (hh : h.state = M.state (insert i T)) :
    (khovanovSteps D).pairs (M.emb i) (M.emb j) h k ↔
      IsPair M.code T i j (M.restrict h) (M.restrict k) := by
  have he : h.state.erase (M.emb i) = M.state T := by
    rw [hh, M.state_insert, Finset.erase_insert (by simpa [M.mem_state] using hi)]
  show (IsLadybug D (h.state.erase (M.emb i)) (M.emb i) (M.emb j) → _) ↔ _
  rw [he, M.isLadybug_iff hij hi hj]
  exact Iff.rfl

theorem partner_to_model (hg : g.state = M.state T)
    (hp : (khovanovSteps D).Partner g (M.emb i) (M.emb j) h y k) :
    IsSlotPartner M.code T i j (M.restrict g) (M.restrict h) (M.restrict y) (M.restrict k) ∧
      h.state = M.state (insert i T) ∧ y.state = M.state (insert j (insert i T)) ∧
      k.state = M.state (insert j T) ∧ M.AgreeOutside g h ∧ M.AgreeOutside h y ∧
      M.AgreeOutside g k := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hp
  obtain ⟨sh, a₁, o₁⟩ := (step_iff hg).1 h₁
  obtain ⟨sy, a₂, o₂⟩ := (step_iff sh).1 h₂
  obtain ⟨sk, a₃, o₃⟩ := (step_iff hg).1 h₃
  obtain ⟨-, a₄, -⟩ := (step_iff sk).1 h₄
  exact ⟨⟨a₁, a₂, a₃, a₄,
    (pairs_iff (fun e => a₂.notMem (by rw [← e]; exact Finset.mem_insert_self _ _))
      a₁.notMem a₃.notMem sh).1 h₅⟩, sh, sy, sk, o₁, o₂, o₃⟩

theorem partner_of_model (hg : g.state = M.state T)
    (hp : IsSlotPartner M.code T i j (M.restrict g) (M.restrict h) (M.restrict y) (M.restrict k))
    (hh : h.state = M.state (insert i T)) (hy : y.state = M.state (insert j (insert i T)))
    (hk : k.state = M.state (insert j T)) (oh : M.AgreeOutside g h) (oy : M.AgreeOutside h y)
    (ok : M.AgreeOutside g k) :
    (khovanovSteps D).Partner g (M.emb i) (M.emb j) h y k := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := hp
  exact ⟨(step_iff hg).2 ⟨hh, a₁, oh⟩, (step_iff hh).2 ⟨hy, a₂, oy⟩,
    (step_iff hg).2 ⟨hk, a₃, ok⟩,
    (step_iff hk).2 ⟨by rw [hy, Finset.insert_comm], a₄, ok.symm.trans (oh.trans oy)⟩,
    (pairs_iff (fun e => a₂.notMem (by rw [← e]; exact Finset.mem_insert_self _ _)) a₁.notMem
      a₃.notMem hh).2 a₅⟩

end LocalModel

variable {D : UnorientedDiagram}

/-- The path through `h` and `y` has a partner, whose partner it is. -/
theorem exists_khovanovPartner (hD : D.IsPlanar) {g h y : KhovanovGenerator D}
    {a b : Fin D.numCrossings} (h₁ : (khovanovSteps D).Step a g h)
    (h₂ : (khovanovSteps D).Step b h y) :
    ∃ k, (khovanovSteps D).Partner g a b h y k ∧ (khovanovSteps D).Partner g b a k y h ∧
      ∀ k', (khovanovSteps D).Partner g a b h y k' → k' = k := by
  have hab : a ≠ b := fun e => h₂.1 (h₁.2.1 ▸ e ▸ Finset.mem_insert_self _ _)
  have hb : b ∉ g.state := fun e => h₂.1 (h₁.2.1 ▸ Finset.mem_insert_of_mem e)
  have he : Function.Injective ![a, b] := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [hab.symm]
  obtain ⟨M, hn, hemb⟩ := LocalModel.nonempty_localModel hD g.state ![a, b] he
    (fun c => by fin_cases c; exacts [h₁.1, hb])
  let i : Fin M.code.numCrossings := Fin.cast hn.symm 0
  let j : Fin M.code.numCrossings := Fin.cast hn.symm 1
  have hi : M.emb i = a := by rw [hemb]; rfl
  have hj : M.emb j = b := by rw [hemb]; rfl
  have hg : g.state = M.state ∅ := M.state_empty.symm
  rw [← hi] at h₁
  rw [← hj] at h₂
  obtain ⟨sh, a₁, o₁⟩ := (LocalModel.step_iff hg).1 h₁
  obtain ⟨sy, a₂, o₂⟩ := (LocalModel.step_iff sh).1 h₂
  obtain ⟨K, hK, hK', huniq⟩ := existsUnique_slotPartner M.isPlanar hn a₁ a₂
  obtain ⟨k, sk, rk, ok⟩ := LocalModel.exists_lift (M := M) ∅ (insert j ∅) hg hK.2.2.1.const'
  refine ⟨k, ?_, ?_, fun k' hk' => ?_⟩
  · rw [← hi, ← hj]
    exact LocalModel.partner_of_model hg (rk.symm ▸ hK) sh sy sk o₁ o₂ ok
  · rw [← hi, ← hj]
    exact LocalModel.partner_of_model hg (rk.symm ▸ hK') sk (by rw [sy, Finset.insert_comm]) sh ok
      (ok.symm.trans (o₁.trans o₂)) o₁
  · rw [← hi, ← hj] at hk'
    obtain ⟨hp, -, -, sk', -, -, ok'⟩ := LocalModel.partner_to_model hg hk'
    exact LocalModel.ext_of_agreeOutside sk' sk ((huniq _ hp).trans rk.symm) (ok'.symm.trans ok)

theorem khovanovSteps_isCoherent (hD : D.IsPlanar) : (khovanovSteps D).IsCoherent where
  existsUnique_partner h₁ h₂ := by
    obtain ⟨k, hk, -, huniq⟩ := exists_khovanovPartner hD h₁ h₂
    exact ⟨k, hk, huniq⟩
  partner_symm hp := by
    obtain ⟨k, -, hk', huniq⟩ := exists_khovanovPartner hD hp.1 hp.2.1
    rw [huniq _ hp]
    exact hk'
  hexagon {g a b c h y z k m k' m' h' y'} p₁ p₂ p₃ p₄ p₅ p₆ := by
    have mem_ins : ∀ {x : Fin D.numCrossings} {u v : KhovanovGenerator D},
        (khovanovSteps D).Step x u v → x ∈ v.state ∧ ∀ w, w ∈ u.state → w ∈ v.state :=
      fun hs => hs.2.1 ▸ ⟨Finset.mem_insert_self _ _, fun _ hw => Finset.mem_insert_of_mem hw⟩
    have hab : a ≠ b := fun e => p₁.2.1.1 (e ▸ (mem_ins p₁.1).1)
    have hbc : b ≠ c := fun e => p₃.2.1.1 (e ▸ (mem_ins p₃.1).1)
    have hac : a ≠ c := fun e => p₅.2.1.1 (e ▸ (mem_ins p₅.1).1)
    have hb : b ∉ g.state := p₁.2.2.1.1
    have hc : c ∉ g.state := p₃.2.2.1.1
    have he : Function.Injective ![a, b, c] := by
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all [hab.symm, hbc.symm, hac.symm]
    obtain ⟨M, hn, hemb⟩ := LocalModel.nonempty_localModel hD g.state ![a, b, c] he
      (fun c' => by fin_cases c'; exacts [p₁.1.1, hb, hc])
    let i₀ : Fin M.code.numCrossings := Fin.cast hn.symm 0
    let i₁ : Fin M.code.numCrossings := Fin.cast hn.symm 1
    let i₂ : Fin M.code.numCrossings := Fin.cast hn.symm 2
    have e₀ : M.emb i₀ = a := by rw [hemb]; rfl
    have e₁ : M.emb i₁ = b := by rw [hemb]; rfl
    have e₂ : M.emb i₂ = c := by rw [hemb]; rfl
    have hg : g.state = M.state ∅ := M.state_empty.symm
    subst e₀ e₁ e₂
    obtain ⟨q₁, sh, sy, sk, oh, oy, ok⟩ := LocalModel.partner_to_model hg p₁
    obtain ⟨q₂, -, -, sm, -, -, -⟩ := LocalModel.partner_to_model sk p₂
    obtain ⟨q₃, -, -, sk', -, -, ok'⟩ := LocalModel.partner_to_model hg p₃
    obtain ⟨q₄, -, -, sm', -, -, om'⟩ := LocalModel.partner_to_model sk' p₄
    obtain ⟨q₅, -, -, sh', -, -, oh'⟩ := LocalModel.partner_to_model hg p₅
    obtain ⟨q₆, -, -, sy', -, -, oy'⟩ := LocalModel.partner_to_model sh' p₆
    obtain ⟨eh, ey⟩ := slotHexagon M.isPlanar hn (a := i₀) (b := i₁) (c := i₂) rfl rfl rfl
      q₁ q₂ q₃ q₄ q₅ q₆
    refine ⟨LocalModel.ext_of_agreeOutside sh' sh eh (oh'.symm.trans oh), ?_⟩
    refine LocalModel.ext_of_agreeOutside sy' ?_ ey ((oh'.trans oy').symm.trans (oh.trans oy))
    rw [sy]

end LinkHomology

end Canon
