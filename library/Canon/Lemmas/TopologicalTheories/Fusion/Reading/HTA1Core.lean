/-
The two sides of (HTA1) with read cells, abstractly.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Pentagon

/-!
# The two sides of (HTA1) with read cells

The shapes of the two pastings of (HTA1) in an arbitrary bicategory, with loops in place of the
associators. If the loops are trivialised and the cells read, the read equation gives the equation.

* `FarTopology.Fusion.Reads.bcomp`: readings compose along coherence.
* `FarTopology.Fusion.core_hta1_reads`: the equation.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace FarTopology.Fusion

open OppEnd (cohThreeTwo)

variable {Q : Type u} [Bicategory.{w, v} Q]

/-- Readings compose along coherence. -/
theorem Reads.bcomp {a b : Q} {f g h i f' g' h' i' : a ⟶ b} [BicategoricalCoherence g h]
    [BicategoricalCoherence g' h'] {η : f ⟶ g} {θ : h ⟶ i} {η' : f' ⟶ g'} {θ' : h' ⟶ i'}
    {ea : f ≅ f'} {eb : g ≅ g'} {ec : h ≅ h'} {ed : i ≅ i'} (hη : Reads η ea eb η')
    (hθ : Reads θ ec ed θ')
    (hc : Reads (BicategoricalCoherence.iso : g ≅ h).hom eb ec
      (BicategoricalCoherence.iso : g' ≅ h').hom) :
    Reads (η ⊗≫ θ) ea ed (η' ⊗≫ θ') :=
  hη.comp (hc.comp hθ)

variable {o₀ o₁ o₂ o₂' o₃ o₄ o₅ o₆ o₇ o₈ o₉ o₁₀ o₁₁ o₁₂ : Q}

/-- **The equation of (HTA1) from the read one.** -/
theorem core_hta1_reads
    {P₁ p₁ : o₀ ⟶ o₁} {P₂ p₂ : o₁ ⟶ o₂} {RC R : o₂ ⟶ o₃} {F₀ : o₃ ⟶ o₄} {F₁ : o₄ ⟶ o₅}
    {F₂ : o₅ ⟶ o₆} {F₃ : o₃ ⟶ o₁₂} {F₄ : o₁₂ ⟶ o₆} {E e : o₂ ⟶ o₂'} {RC' R' : o₂' ⟶ o₄}
    {Aa B₀ Ad A₁ A₂ : o₀ ⟶ o₀} {Am : o₇ ⟶ o₇} {Ab : o₁ ⟶ o₁} {Ac : o₁₀ ⟶ o₁₀}
    {V V' v : o₀ ⟶ o₇} {U u : o₇ ⟶ o₂'} {Q₁ q : o₇ ⟶ o₈} {rc r : o₈ ⟶ o₅} {G g : o₈ ⟶ o₉}
    {rc' r' : o₉ ⟶ o₆} {T₁ S₁ s : o₀ ⟶ o₁₀} {T₂ t : o₁₀ ⟶ o₉} {K₁ : o₀ ⟶ o₁} {K k : o₁ ⟶ o₁₁}
    {W w : o₁₀ ⟶ o₁₁} {lc l : o₁₁ ⟶ o₁₂}
    {ep₁ : P₁ ≅ p₁} {ep₂ : P₂ ≅ p₂} {eE : E ≅ e} {eAa : Aa ≅ 𝟙 o₀} {eB : B₀ ≅ 𝟙 o₀}
    {eAd : Ad ≅ 𝟙 o₀} {eA₁ : A₁ ≅ 𝟙 o₀} {eA₂ : A₂ ≅ 𝟙 o₀} {eAm : Am ≅ 𝟙 o₇}
    {eAb : Ab ≅ 𝟙 o₁} {eAc : Ac ≅ 𝟙 o₁₀} {eV : V ≅ v} {eV' : V' ≅ v} {eU : U ≅ u}
    {eQ : Q₁ ≅ q} {eG : G ≅ g} {eT₁ : T₁ ≅ s} {eS : S₁ ≅ s} {eT₂ : T₂ ≅ t} {eK₁ : K₁ ≅ p₁}
    {eK : K ≅ k} {eW : W ≅ w} {eR : RC ≅ R} {eR' : RC' ≅ R'} {er : rc ≅ r}
    {er' : rc' ≅ r'} {el : lc ≅ l}
    {X₁ : RC ≫ F₀ ⟶ E ≫ RC'} {N₁ : R ≫ F₀ ⟶ e ≫ R'}
    {Ω₁ : P₁ ≫ P₂ ≫ E ⟶ Aa ≫ V ≫ U} {ω₁ : p₁ ≫ p₂ ≫ e ⟶ v ≫ u}
    {Ω₂ : U ≫ RC' ≫ F₁ ⟶ Am ≫ Q₁ ≫ rc} {ω₂ : u ≫ R' ≫ F₁ ⟶ q ≫ r}
    {n₄ : V ≫ Am ⟶ B₀ ≫ V'}
    {X₂ : rc ≫ F₂ ⟶ G ≫ rc'} {N₂ : r ≫ F₂ ⟶ g ≫ r'}
    {Ω₃ : V' ≫ Q₁ ≫ G ⟶ Ad ≫ T₁ ≫ T₂} {ω₃ : v ≫ q ≫ g ⟶ s ≫ t}
    {π' : Aa ≫ B₀ ≫ Ad ⟶ A₁ ≫ A₂}
    {S₀ : F₀ ≫ F₁ ≫ F₂ ⟶ F₃ ≫ F₄} {σ : F₀ ≫ F₁ ≫ F₂ ⟶ F₃ ≫ F₄}
    {Ω₄ : P₂ ≫ RC ≫ F₃ ⟶ Ab ≫ K ≫ lc} {ω₄ : p₂ ≫ R ≫ F₃ ⟶ k ≫ l}
    {n₃ : P₁ ≫ Ab ⟶ A₁ ≫ K₁}
    {n₅ : K₁ ≫ K ⟶ S₁ ≫ W} {nI : p₁ ≫ k ⟶ s ≫ w}
    {Ω₅ : W ≫ lc ≫ F₄ ⟶ Ac ≫ T₂ ≫ rc'} {ω₅ : w ≫ l ≫ F₄ ⟶ t ≫ r'}
    {n₆ : S₁ ≫ Ac ⟶ A₂ ≫ T₁}
    (hX₁ : Reads X₁ (readComp eR (Iso.refl F₀)) (readComp eE eR') N₁)
    (hΩ₁ : Reads Ω₁ (readComp ep₁ (readComp ep₂ eE)) (readComp eAa (readComp eV eU))
      (ω₁ ≫ (λ_ _).inv))
    (hΩ₂ : Reads Ω₂ (readComp eU (readComp eR' (Iso.refl F₁)))
      (readComp eAm (readComp eQ er)) (ω₂ ≫ (λ_ _).inv))
    (hn₄ : Reads n₄ (readComp eV eAm) (readComp eB eV') ((ρ_ _).hom ≫ (λ_ _).inv))
    (hX₂ : Reads X₂ (readComp er (Iso.refl F₂)) (readComp eG er') N₂)
    (hΩ₃ : Reads Ω₃ (readComp eV' (readComp eQ eG)) (readComp eAd (readComp eT₁ eT₂))
      (ω₃ ≫ (λ_ _).inv))
    (hπ : Reads π' (readComp eAa (readComp eB eAd)) (readComp eA₁ eA₂) (cohThreeTwo o₀))
    (hσ : Reads S₀ (readComp (Iso.refl F₀) (readComp (Iso.refl F₁) (Iso.refl F₂)))
      (readComp (Iso.refl F₃) (Iso.refl F₄)) σ)
    (hΩ₄ : Reads Ω₄ (readComp ep₂ (readComp eR (Iso.refl F₃)))
      (readComp eAb (readComp eK el)) (ω₄ ≫ (λ_ _).inv))
    (hn₃ : Reads n₃ (readComp ep₁ eAb) (readComp eA₁ eK₁) ((ρ_ _).hom ≫ (λ_ _).inv))
    (hn₅ : Reads n₅ (readComp eK₁ eK) (readComp eS eW) nI)
    (hΩ₅ : Reads Ω₅ (readComp eW (readComp el (Iso.refl F₄)))
      (readComp eAc (readComp eT₂ er')) (ω₅ ≫ (λ_ _).inv))
    (hn₆ : Reads n₆ (readComp eS eAc) (readComp eA₂ eT₁) ((ρ_ _).hom ≫ (λ_ _).inv))
    (h : 𝟙 (p₁ ≫ p₂ ≫ R ≫ F₀ ≫ F₁ ≫ F₂) ⊗≫ (p₁ ≫ p₂) ◁ N₁ ▷ (F₁ ≫ F₂) ⊗≫
        ω₁ ▷ (R' ≫ F₁ ≫ F₂) ⊗≫ v ◁ ω₂ ▷ F₂ ⊗≫ (v ≫ q) ◁ N₂ ⊗≫ ω₃ ▷ r' ⊗≫
        𝟙 (s ≫ t ≫ r') =
      𝟙 (p₁ ≫ p₂ ≫ R ≫ F₀ ≫ F₁ ≫ F₂) ⊗≫ (p₁ ≫ p₂ ≫ R) ◁ σ ⊗≫ p₁ ◁ ω₄ ▷ F₄ ⊗≫
        nI ▷ (l ≫ F₄) ⊗≫ s ◁ ω₅ ⊗≫ 𝟙 (s ≫ t ≫ r')) :
    𝟙 (P₁ ≫ P₂ ≫ RC ≫ F₀ ≫ F₁ ≫ F₂) ⊗≫ (P₁ ≫ P₂) ◁ X₁ ▷ (F₁ ≫ F₂) ⊗≫
        Ω₁ ▷ (RC' ≫ F₁ ≫ F₂) ⊗≫ (Aa ≫ V) ◁ Ω₂ ▷ F₂ ⊗≫ Aa ◁ n₄ ▷ (Q₁ ≫ rc ≫ F₂) ⊗≫
        (Aa ≫ B₀ ≫ V' ≫ Q₁) ◁ X₂ ⊗≫ (Aa ≫ B₀) ◁ Ω₃ ▷ rc' ⊗≫ π' ▷ (T₁ ≫ T₂ ≫ rc') ⊗≫
        𝟙 (A₁ ≫ A₂ ≫ T₁ ≫ T₂ ≫ rc') =
      𝟙 (P₁ ≫ P₂ ≫ RC ≫ F₀ ≫ F₁ ≫ F₂) ⊗≫ (P₁ ≫ P₂ ≫ RC) ◁ S₀ ⊗≫ P₁ ◁ Ω₄ ▷ F₄ ⊗≫
        n₃ ▷ (K ≫ lc ≫ F₄) ⊗≫ A₁ ◁ n₅ ▷ (lc ≫ F₄) ⊗≫ (A₁ ≫ S₁) ◁ Ω₅ ⊗≫
        A₁ ◁ n₆ ▷ (T₂ ≫ rc') ⊗≫ 𝟙 (A₁ ≫ A₂ ≫ T₁ ≫ T₂ ≫ rc') := by
  let G₁ := Iso.refl F₁
  let G₂ := Iso.refl F₂
  let es := readComp ep₁ (readComp ep₂ (readComp eR
    (readComp (Iso.refl F₀) (readComp G₁ G₂))))
  let et := readComp eA₁ (readComp eA₂ (readComp eT₁ (readComp eT₂ er')))
  refine Reads.eq
    (Reads.bcomp (Reads.id (ef := es))
      (Reads.bcomp ((hX₁.whiskerRight (ep := readComp G₁ G₂)).whiskerLeft
          (ep := readComp ep₁ ep₂))
        (Reads.bcomp (hΩ₁.whiskerRight (ep := readComp eR' (readComp G₁ G₂)))
          (Reads.bcomp ((hΩ₂.whiskerRight (ep := G₂)).whiskerLeft (ep := readComp eAa eV))
            (Reads.bcomp ((hn₄.whiskerRight (ep := readComp eQ (readComp er G₂)))
                |>.whiskerLeft (ep := eAa))
              (Reads.bcomp (hX₂.whiskerLeft
                  (ep := readComp eAa (readComp eB (readComp eV' eQ))))
                (Reads.bcomp ((hΩ₃.whiskerRight (ep := er')).whiskerLeft
                    (ep := readComp eAa eB))
                  (Reads.bcomp (hπ.whiskerRight
                      (ep := readComp eT₁ (readComp eT₂ er')))
                    (Reads.id (ef := et)) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
    (Reads.bcomp (Reads.id (ef := es))
      (Reads.bcomp (hσ.whiskerLeft (ep := readComp ep₁ (readComp ep₂ eR)))
        (Reads.bcomp ((hΩ₄.whiskerRight (ep := Iso.refl F₄)).whiskerLeft (ep := ep₁))
          (Reads.bcomp (hn₃.whiskerRight
              (ep := readComp eK (readComp el (Iso.refl F₄))))
            (Reads.bcomp ((hn₅.whiskerRight (ep := readComp el (Iso.refl F₄)))
                |>.whiskerLeft (ep := eA₁))
              (Reads.bcomp (hΩ₅.whiskerLeft (ep := readComp eA₁ eS))
                (Reads.bcomp ((hn₆.whiskerRight (ep := readComp eT₂ er')).whiskerLeft
                    (ep := eA₁))
                  (Reads.id (ef := et)) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  rotate_right
  · calc
      _ = 𝟙 (p₁ ≫ p₂ ≫ R ≫ F₀ ≫ F₁ ≫ F₂) ⊗≫
            (𝟙 (p₁ ≫ p₂ ≫ R ≫ F₀ ≫ F₁ ≫ F₂) ⊗≫ (p₁ ≫ p₂) ◁ N₁ ▷ (F₁ ≫ F₂) ⊗≫
              ω₁ ▷ (R' ≫ F₁ ≫ F₂) ⊗≫ v ◁ ω₂ ▷ F₂ ⊗≫ (v ≫ q) ◁ N₂ ⊗≫ ω₃ ▷ r' ⊗≫
              𝟙 (s ≫ t ≫ r')) ⊗≫ 𝟙 (𝟙 o₀ ≫ 𝟙 o₀ ≫ s ≫ t ≫ r') := by bicategory
      _ = _ := by rw [h]; bicategory
  all_goals
    simp only [es, et, G₁, G₂, Reads, readComp, Iso.trans_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom,      Iso.refl_hom, BicategoricalCoherence.iso, Iso.symm_hom]
    bicategory

end FarTopology.Fusion

end
