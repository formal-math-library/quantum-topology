import Canon.Lemmas.RefinedNotions.Structured.Composite

/-!
# Inclusions of the sides of 2-bordisms

An inclusion of the cylinders that are sides of 2-bordisms is, at its two ends, the inclusion of the
manifolds over which they stand. The identity of every side is such an inclusion, and where an
inclusion of 2-bordisms restricts to the sides it satisfies this condition.

## Main definitions

* `RefinedNotions.Structured.inclusionRefl`: the identity of an `F`-haloed manifold.

## Main results

* `RefinedNotions.Structured.agreeOnComp_sideA`, `RefinedNotions.Structured.agreeOnComp_sideB`: the
  condition at the two ends follows from the corners of the 2-bordisms.
-/

open CategoryTheory Set SmoothManifoldCat SmoothManifoldCat.CoorientedHalation
open Pseudofunctor.CoGrothendieck

universe v u

noncomputable section

namespace RefinedNotions.Structured

section Restriction

variable {d : ℕ}
  {F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ) Cat.{v, u}}
  {X₀ X₁ X₂ X₃ : SmoothManifoldCat} {h₀ : X₀.CoorientedHalation d}
  {h₁ : X₁.CoorientedHalation d} {h₂ : X₂.CoorientedHalation d} {h₃ : X₃.CoorientedHalation d}
  {φ : X₀.M → X₁.M} {ψ : X₁.M → X₂.M} {ρ : h₀.FStructure F} {σ : h₁.FStructure F}
  {τ : h₂.FStructure F} {g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ)}
  {g' : h₁.Germ h₂.Y (h₂.emb.toFun ∘ ψ)} {P : ∫ᶜ F}

/-- The identity carries every morphism to itself. -/
theorem carries_refl (p : P ⟶ total ρ) : Carries (.refl ρ) p p :=
  have h : p.base ≫ (left (.refl ρ)).base = p.base := Category.comp_id _
  ⟨lift (left (.refl ρ)) p p.base h, lift_comp _ p _ h, lift_comp (left (.refl ρ)) p _ h⟩

/-- Two maps of `F`-structures, one after the other, on some neighbourhood. -/
theorem exists_carries (s : ρ.Restriction σ g) (r : σ.Restriction τ g') :
    ∃ (P : ∫ᶜ F) (p : P ⟶ total ρ) (x : P ⟶ total σ) (q : P ⟶ total τ),
      IsNear ρ p ∧ Carries s p x ∧ Carries r x q := by
  obtain ⟨_, t, h⟩ := exists_factors s r
  obtain ⟨P, p, x, q, hp, hs, hr, -⟩ := factors_iff.1 h
  exact ⟨P, p, x, q, hp, hs, hr⟩

/-- The two composites of maps of `F`-structures that agree near `X₀` agree at the image `x` of
a small neighbourhood. -/
theorem IsNear.exists_agreeOn {X : SmoothManifoldCat} {h : X.CoorientedHalation d}
    {κ : h.FStructure F} {p : P ⟶ total κ} (hp : IsNear κ p) {φ₁ : X₀.M → X₁.M}
    {φ₂ : X₀.M → X₂.M} {ψ₁ : X₁.M → X₃.M} {ψ₂ : X₂.M → X₃.M} {σ₁ : h₁.FStructure F}
    {σ₂ : h₂.FStructure F} {τ : h₃.FStructure F} {g₁ : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ₁)}
    {g₂ : h₀.Germ h₂.Y (h₂.emb.toFun ∘ φ₂)} {χ₁ : h₁.Germ h₃.Y (h₃.emb.toFun ∘ ψ₁)}
    {χ₂ : h₂.Germ h₃.Y (h₃.emb.toFun ∘ ψ₂)} {s₁ : ρ.Restriction σ₁ g₁}
    {r₁ : σ₁.Restriction τ χ₁} {s₂ : ρ.Restriction σ₂ g₂} {r₂ : σ₂.Restriction τ χ₂}
    (hs : s₁.AgreeOn r₁ s₂ r₂) {x : P ⟶ total ρ} {θ : X.M → X₀.M}
    (hx : ∀ u a, ManifoldWithInclusions.Hom.toFun p.base u = κ.toFun a →
      ManifoldWithInclusions.Hom.toFun x.base u = ρ.toFun (θ a)) :
    ∃ (Q : ∫ᶜ F) (a : Q ⟶ P) (y : Q ⟶ total σ₁) (z : Q ⟶ total σ₂) (q : Q ⟶ total τ),
      IsNear κ (a ≫ p) ∧ Carries s₁ (a ≫ x) y ∧ Carries r₁ y q ∧ Carries s₂ (a ≫ x) z ∧
        Carries r₂ z q := by
  obtain ⟨P', p', y, z, q, hp', hs₁, hr₁, hs₂, hr₂⟩ := agreeOn_iff.1 hs
  obtain ⟨Q, a, b, hab, hQ⟩ := hp.exists_comp (fun u v h => ⟨θ v, (hx u v h).symm⟩) hp'
  exact ⟨Q, a, b ≫ y, b ≫ z, b ≫ q, hQ, hab ▸ hs₁.comp b, hr₁.comp b, hab ▸ hs₂.comp b,
    hr₂.comp b⟩

/-- The inclusion of the end of a side in the side, as it stands in a corner of a 2-bordism. -/
private abbrev cornerEnd {X Y Z S : SmoothManifoldCat}
    {hX : X.CoorientedHalation d} {hY : Y.CoorientedHalation d} {hZ : Z.CoorientedHalation d}
    {hS : S.CoorientedHalation d} {ρ : hX.FStructure F} {σ : hY.FStructure F}
    {ω : hZ.FStructure F} {τ : hS.FStructure F} {fa : X.M → Y.M} {fb : Y.M → S.M}
    {ft : X.M → X.M} {fc : X.M → Z.M} {fe : Z.M → S.M}
    {ga : hX.Germ hY.Y (hY.emb.toFun ∘ fa)} {gb : hY.Germ hS.Y (hS.emb.toFun ∘ fb)}
    {gt : hX.Germ hX.Y (hX.emb.toFun ∘ ft)} {gc : hX.Germ hZ.Y (hZ.emb.toFun ∘ fc)}
    {ge : hZ.Germ hS.Y (hS.emb.toFun ∘ fe)} {a : ρ.Restriction σ ga} {b : σ.Restriction τ gb}
    {t : ρ.Restriction ρ gt} {c : ρ.Restriction ω gc} {e : ω.Restriction τ ge}
    (_ : FStructure.Restriction.AgreeOnComp (.refl ρ) a b t c e) : ρ.Restriction ω gc := c

/-- What the corners of two 2-bordisms say about an inclusion `r` of the first in the second, which
is `v` on a 1-bordism and `s` on a side: at the end of the side `s` is the inclusion `i` of the end
of the 1-bordism, up to the turns `t` and `t'`. -/
theorem agreeOnComp_of_corner {X X' Y Y' Z Z' S S' : SmoothManifoldCat}
    {hX : X.CoorientedHalation d} {hX' : X'.CoorientedHalation d} {hY : Y.CoorientedHalation d}
    {hY' : Y'.CoorientedHalation d} {hZ : Z.CoorientedHalation d} {hZ' : Z'.CoorientedHalation d}
    {hS : S.CoorientedHalation d} {hS' : S'.CoorientedHalation d} {ρ : hX.FStructure F}
    {ρ' : hX'.FStructure F} {σ : hY.FStructure F} {σ' : hY'.FStructure F} {ω : hZ.FStructure F}
    {ω' : hZ'.FStructure F} {τ : hS.FStructure F} {τ' : hS'.FStructure F} {fa : X.M → Y.M}
    {fa' : X'.M → Y'.M} {fb : Y.M → S.M} {fb' : Y'.M → S'.M} {ft : X.M → X.M} {ft' : X'.M → X'.M}
    {fc : X.M → Z.M} {fc' : X'.M → Z'.M} {fe : Z.M → S.M} {fe' : Z'.M → S'.M} {fi : X.M → X'.M}
    {fv : Y.M → Y'.M} {fs : Z.M → Z'.M} {fr : S.M → S'.M}
    {ga : hX.Germ hY.Y (hY.emb.toFun ∘ fa)} {ga' : hX'.Germ hY'.Y (hY'.emb.toFun ∘ fa')}
    {gb : hY.Germ hS.Y (hS.emb.toFun ∘ fb)} {gb' : hY'.Germ hS'.Y (hS'.emb.toFun ∘ fb')}
    {gt : hX.Germ hX.Y (hX.emb.toFun ∘ ft)} {gt' : hX'.Germ hX'.Y (hX'.emb.toFun ∘ ft')}
    {gc : hX.Germ hZ.Y (hZ.emb.toFun ∘ fc)} {gc' : hX'.Germ hZ'.Y (hZ'.emb.toFun ∘ fc')}
    {ge : hZ.Germ hS.Y (hS.emb.toFun ∘ fe)} {ge' : hZ'.Germ hS'.Y (hS'.emb.toFun ∘ fe')}
    {gi : hX.Germ hX'.Y (hX'.emb.toFun ∘ fi)} {gv : hY.Germ hY'.Y (hY'.emb.toFun ∘ fv)}
    {gs : hZ.Germ hZ'.Y (hZ'.emb.toFun ∘ fs)} {gr : hS.Germ hS'.Y (hS'.emb.toFun ∘ fr)}
    {a : ρ.Restriction σ ga} {a' : ρ'.Restriction σ' ga'} {b : σ.Restriction τ gb}
    {b' : σ'.Restriction τ' gb'} {t : ρ.Restriction ρ gt} {t' : ρ'.Restriction ρ' gt'}
    {c : ρ.Restriction ω gc} {c' : ρ'.Restriction ω' gc'} {e : ω.Restriction τ ge}
    {e' : ω'.Restriction τ' ge'} {i : ρ.Restriction ρ' gi} {v : σ.Restriction σ' gv}
    {s : ω.Restriction ω' gs} {r : τ.Restriction τ' gr}
    (h : FStructure.Restriction.AgreeOnComp (.refl ρ) a b t c e)
    (h' : FStructure.Restriction.AgreeOnComp (.refl ρ') a' b' t' c' e') (ha : a.AgreeOn v i a')
    (hb : b.AgreeOn r v b') (he : e.AgreeOn r s e') : t.AgreeOnComp c s i t' c' := by
  obtain ⟨P, p, x₀, x, y, z, q, hp, ⟨h₀, hax, hbx⟩, hty, hcy, hez⟩ := agreeOnComp_iff.1 h
  obtain rfl : p = x₀ := (carries_refl p).eq h₀
  obtain ⟨P', p', x₀', x', y', z', q', hp', ⟨h₀', hax', hbx'⟩, hty', hcy', hez'⟩ :=
    agreeOnComp_iff.1 h'
  obtain rfl : p' = x₀' := (carries_refl p').eq h₀'
  obtain ⟨P₁, k₁, q₁, z₁, w₁, hp₁, he₁, hr₁, hs₁, he₁'⟩ := hp.exists_agreeOn he (x := z)
    fun _ _ hu => hcy.apply (hty.apply hu)
  obtain ⟨P₂, k₂, q₂, z₂, w₂, hp₂, hb₂, hr₂, hv₂, hb₂'⟩ := hp₁.exists_agreeOn hb (x := k₁ ≫ x)
    fun _ _ hu => (hax.comp k₁).apply hu
  obtain ⟨P₃, k₃, x₃, y₃, w₃, hp₃, ha₃, hv₃, hi₃, ha₃'⟩ := hp₂.exists_agreeOn ha
    (x := k₂ ≫ k₁ ≫ p) (θ := id) fun _ _ hu => hu
  obtain ⟨Q, k₄, l, hkl, hQ⟩ := hp₃.exists_comp (x := y₃)
    (fun _ _ hu => ⟨_, (hi₃.apply hu).symm⟩) hp'
  obtain rfl : q₁ = k₁ ≫ q := he₁.eq (hez.comp k₁)
  obtain rfl : q₂ = k₂ ≫ k₁ ≫ q := hb₂.eq ((hbx.comp k₁).comp k₂)
  obtain rfl : w₂ = k₂ ≫ w₁ := hr₂.eq (hr₁.comp k₂)
  obtain rfl : x₃ = k₃ ≫ k₂ ≫ k₁ ≫ x := ha₃.eq (((hax.comp k₁).comp k₂).comp k₃)
  obtain rfl : w₃ = k₃ ≫ z₂ := hv₃.eq (hv₂.comp k₃)
  have h₁ : k₄ ≫ k₃ ≫ z₂ = l ≫ x' := (ha₃'.comp k₄).eq (hkl ▸ hax'.comp l)
  have h₂ : k₄ ≫ k₃ ≫ k₂ ≫ w₁ = l ≫ q' := ((hb₂'.comp k₃).comp k₄).eq (h₁ ▸ hbx'.comp l)
  have h₃ : k₄ ≫ k₃ ≫ k₂ ≫ z₁ = l ≫ z' :=
    (((he₁'.comp k₂).comp k₃).comp k₄).eq_left (h₂ ▸ hez'.comp l)
  exact agreeOnComp_iff.2 ⟨Q, _, _, _, _, _, _, hQ, ⟨(((hty.comp k₁).comp k₂).comp k₃).comp k₄,
    (((hcy.comp k₁).comp k₂).comp k₃).comp k₄, ((hs₁.comp k₂).comp k₃).comp k₄⟩, hi₃.comp k₄,
    hkl ▸ hty'.comp l, h₃ ▸ hcy'.comp l⟩

/-- The form of `agreeOnComp_of_corner` in which `t` and `t'` are maps between two manifolds, as
from an end of a side to the manifold over which the side stands. -/
theorem agreeOnComp_of_corner_turn {X X' W W' Y Y' Z Z' S S' : SmoothManifoldCat}
    {hX : X.CoorientedHalation d} {hX' : X'.CoorientedHalation d}
    {hW : W.CoorientedHalation d} {hW' : W'.CoorientedHalation d}
    {hY : Y.CoorientedHalation d} {hY' : Y'.CoorientedHalation d}
    {hZ : Z.CoorientedHalation d} {hZ' : Z'.CoorientedHalation d}
    {hS : S.CoorientedHalation d} {hS' : S'.CoorientedHalation d}
    {ρ : hX.FStructure F} {ρ' : hX'.FStructure F} {κ : hW.FStructure F} {κ' : hW'.FStructure F}
    {σ : hY.FStructure F} {σ' : hY'.FStructure F} {ω : hZ.FStructure F} {ω' : hZ'.FStructure F}
    {τ : hS.FStructure F} {τ' : hS'.FStructure F}
    {fa : X.M → Y.M} {fa' : X'.M → Y'.M} {fb : Y.M → S.M} {fb' : Y'.M → S'.M}
    {ft : X.M → W.M} {ft' : X'.M → W'.M} {fc : W.M → Z.M} {fc' : W'.M → Z'.M}
    {fe : Z.M → S.M} {fe' : Z'.M → S'.M} {fi : X.M → X'.M} {fv : Y.M → Y'.M}
    {fs : Z.M → Z'.M} {fr : S.M → S'.M}
    {ga : hX.Germ hY.Y (hY.emb.toFun ∘ fa)} {ga' : hX'.Germ hY'.Y (hY'.emb.toFun ∘ fa')}
    {gb : hY.Germ hS.Y (hS.emb.toFun ∘ fb)} {gb' : hY'.Germ hS'.Y (hS'.emb.toFun ∘ fb')}
    {gt : hX.Germ hW.Y (hW.emb.toFun ∘ ft)} {gt' : hX'.Germ hW'.Y (hW'.emb.toFun ∘ ft')}
    {gc : hW.Germ hZ.Y (hZ.emb.toFun ∘ fc)} {gc' : hW'.Germ hZ'.Y (hZ'.emb.toFun ∘ fc')}
    {ge : hZ.Germ hS.Y (hS.emb.toFun ∘ fe)} {ge' : hZ'.Germ hS'.Y (hS'.emb.toFun ∘ fe')}
    {gi : hX.Germ hX'.Y (hX'.emb.toFun ∘ fi)} {gv : hY.Germ hY'.Y (hY'.emb.toFun ∘ fv)}
    {gs : hZ.Germ hZ'.Y (hZ'.emb.toFun ∘ fs)} {gr : hS.Germ hS'.Y (hS'.emb.toFun ∘ fr)}
    {a : ρ.Restriction σ ga} {a' : ρ'.Restriction σ' ga'}
    {b : σ.Restriction τ gb} {b' : σ'.Restriction τ' gb'}
    {t : ρ.Restriction κ gt} {t' : ρ'.Restriction κ' gt'}
    {c : κ.Restriction ω gc} {c' : κ'.Restriction ω' gc'}
    {e : ω.Restriction τ ge} {e' : ω'.Restriction τ' ge'}
    {i : ρ.Restriction ρ' gi} {v : σ.Restriction σ' gv}
    {s : ω.Restriction ω' gs} {r : τ.Restriction τ' gr}
    (h : (FStructure.Restriction.refl ρ).AgreeOnComp a b t c e)
    (h' : (FStructure.Restriction.refl ρ').AgreeOnComp a' b' t' c' e')
    (ha : a.AgreeOn v i a') (hb : b.AgreeOn r v b') (he : e.AgreeOn r s e') :
    t.AgreeOnComp c s i t' c' := by
  obtain ⟨P, p, x₀, x, y, z, q, hp, ⟨h₀, hax, hbx⟩, hty, hcy, hez⟩ := agreeOnComp_iff.1 h
  obtain rfl : p = x₀ := (carries_refl p).eq h₀
  obtain ⟨P', p', x₀', x', y', z', q', hp', ⟨h₀', hax', hbx'⟩, hty', hcy', hez'⟩ :=
    agreeOnComp_iff.1 h'
  obtain rfl : p' = x₀' := (carries_refl p').eq h₀'
  obtain ⟨P₁, k₁, q₁, z₁, w₁, hp₁, he₁, hr₁, hs₁, he₁'⟩ := hp.exists_agreeOn he (x := z)
    fun _ _ hu => hcy.apply (hty.apply hu)
  obtain ⟨P₂, k₂, q₂, z₂, w₂, hp₂, hb₂, hr₂, hv₂, hb₂'⟩ := hp₁.exists_agreeOn hb (x := k₁ ≫ x)
    fun _ _ hu => (hax.comp k₁).apply hu
  obtain ⟨P₃, k₃, x₃, y₃, w₃, hp₃, ha₃, hv₃, hi₃, ha₃'⟩ := hp₂.exists_agreeOn ha
    (x := k₂ ≫ k₁ ≫ p) (θ := id) fun _ _ hu => hu
  obtain ⟨Q, k₄, l, hkl, hQ⟩ := hp₃.exists_comp (x := y₃)
    (fun _ _ hu => ⟨_, (hi₃.apply hu).symm⟩) hp'
  obtain rfl : q₁ = k₁ ≫ q := he₁.eq (hez.comp k₁)
  obtain rfl : q₂ = k₂ ≫ k₁ ≫ q := hb₂.eq ((hbx.comp k₁).comp k₂)
  obtain rfl : w₂ = k₂ ≫ w₁ := hr₂.eq (hr₁.comp k₂)
  obtain rfl : x₃ = k₃ ≫ k₂ ≫ k₁ ≫ x := ha₃.eq (((hax.comp k₁).comp k₂).comp k₃)
  obtain rfl : w₃ = k₃ ≫ z₂ := hv₃.eq (hv₂.comp k₃)
  have h₁ : k₄ ≫ k₃ ≫ z₂ = l ≫ x' := (ha₃'.comp k₄).eq (hkl ▸ hax'.comp l)
  have h₂ : k₄ ≫ k₃ ≫ k₂ ≫ w₁ = l ≫ q' := ((hb₂'.comp k₃).comp k₄).eq (h₁ ▸ hbx'.comp l)
  have h₃ : k₄ ≫ k₃ ≫ k₂ ≫ z₁ = l ≫ z' :=
    (((he₁'.comp k₂).comp k₃).comp k₄).eq_left (h₂ ▸ hez'.comp l)
  exact agreeOnComp_iff.2 ⟨Q, _, _, _, _, _, _, hQ, ⟨(((hty.comp k₁).comp k₂).comp k₃).comp k₄,
    (((hcy.comp k₁).comp k₂).comp k₃).comp k₄, ((hs₁.comp k₂).comp k₃).comp k₄⟩, hi₃.comp k₄,
    hkl ▸ hty'.comp l, h₃ ▸ hcy'.comp l⟩

end Restriction

variable {n : ℕ}
  {F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} (n + 2))ᵒᵖ) Cat.{v, u}}

/-- The identity of an `F`-haloed manifold, as an inclusion. -/
def inclusionRefl (A : FHaloedObject F) : A.Inclusion A where
  toFun := id
  isSmoothEmbedding := .id
  hom := .refl _
  preservesCoorientation := HaloPair.Hom.preservesCoorientation_refl _
  restriction := .refl _

section TwoBordism

variable {A B A' B' : FHaloedObject F} {V W : FHaloedBordism A B} {V' W' : FHaloedBordism A' B'}
  {cA : A.Side} {cB : B.Side} {cA' : A'.Side} {cB' : B'.Side}
  {i : A.Inclusion A'} {j : B.Inclusion B'} {α : V.TwoBordism W cA cB}
  {β : V'.TwoBordism W' cA' cB'} {v : V.Inclusion V' i j} {w : W.Inclusion W' i j}
  {f : α.S.M → β.S.M} {χ : α.halo.Germ β.halo.Y (β.halo.emb.toFun ∘ f)}
  {r : α.fStructure.Restriction β.fStructure χ}

set_option backward.isDefEq.respectTransparency false in
/-- Where an inclusion of 2-bordisms restricts to a map `s` of the sides over `A`, this map is the
inclusion of `A` at both ends: what an inclusion of sides has to satisfy there is no more than what
2-bordisms demand. -/
theorem agreeOnComp_sideA (hv : α.restrictsV.AgreeOn r v.restriction β.restrictsV)
    (hw : α.restrictsW.AgreeOn r w.restriction β.restrictsW) {k : _ → _}
    {κ : cA.cylinder.bord.halo.top.Germ cA'.cylinder.bord.halo.top.Y
      (cA'.cylinder.bord.halo.top.emb.toFun ∘ k)}
    {s : cA.cylinder.bord.fStructure.Restriction cA'.cylinder.bord.fStructure κ}
    (hs : α.restrictsA.AgreeOn r s β.restrictsA) :
    cA.turnRestriction.AgreeOnComp cA.cylinder.bord.restrictsIn s i.restriction
        cA'.turnRestriction cA'.cylinder.bord.restrictsIn ∧
      cA.turnRestriction.AgreeOnComp cA.cylinder.bord.restrictsOut s i.restriction
        cA'.turnRestriction cA'.cylinder.bord.restrictsOut := by
  constructor
  · exact agreeOnComp_of_corner_turn (t := cA.turnRestriction) (t' := cA'.turnRestriction)
      (c := cA.cylinder.bord.restrictsIn) (c' := cA'.cylinder.bord.restrictsIn)
      (s := s) (i := i.restriction)
      α.agreeOn_zero_A β.agreeOn_zero_A v.restrictsIn_comm hv hs
  · exact agreeOnComp_of_corner_turn (t := cA.turnRestriction) (t' := cA'.turnRestriction)
      (c := cA.cylinder.bord.restrictsOut) (c' := cA'.cylinder.bord.restrictsOut)
      (s := s) (i := i.restriction)
      α.agreeOn_one_A β.agreeOn_one_A w.restrictsIn_comm hw hs

set_option backward.isDefEq.respectTransparency false in
/-- Where an inclusion of 2-bordisms restricts to a map `s` of the sides over `B`, this map is the
inclusion of `B` at both ends. -/
theorem agreeOnComp_sideB (hv : α.restrictsV.AgreeOn r v.restriction β.restrictsV)
    (hw : α.restrictsW.AgreeOn r w.restriction β.restrictsW) {k : _ → _}
    {κ : cB.cylinder.bord.halo.top.Germ cB'.cylinder.bord.halo.top.Y
      (cB'.cylinder.bord.halo.top.emb.toFun ∘ k)}
    {s : cB.cylinder.bord.fStructure.Restriction cB'.cylinder.bord.fStructure κ}
    (hs : α.restrictsB.AgreeOn r s β.restrictsB) :
    cB.turnRestriction.AgreeOnComp cB.cylinder.bord.restrictsIn s j.restriction
        cB'.turnRestriction cB'.cylinder.bord.restrictsIn ∧
      cB.turnRestriction.AgreeOnComp cB.cylinder.bord.restrictsOut s j.restriction
        cB'.turnRestriction cB'.cylinder.bord.restrictsOut := by
  constructor
  · exact agreeOnComp_of_corner_turn (t := cB.turnRestriction) (t' := cB'.turnRestriction)
      (c := cB.cylinder.bord.restrictsIn) (c' := cB'.cylinder.bord.restrictsIn)
      (s := s) (i := j.restriction)
      α.agreeOn_zero_B β.agreeOn_zero_B v.restrictsOut_comm hv hs
  · exact agreeOnComp_of_corner_turn (t := cB.turnRestriction) (t' := cB'.turnRestriction)
      (c := cB.cylinder.bord.restrictsOut) (c' := cB'.cylinder.bord.restrictsOut)
      (s := s) (i := j.restriction)
      α.agreeOn_one_B β.agreeOn_one_B w.restrictsOut_comm hw hs

end TwoBordism

end RefinedNotions.Structured
