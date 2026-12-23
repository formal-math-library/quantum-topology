import Canon.Lemmas.LanglandsTheory.Hecke.Unit.ColouredDetection
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Carries

/-!
# Pairs of colours and a module part

When the colours and the value along a map that forgets them identify the fibre over a tuple with a
product, a family of objects over the tuple is the same as a family of colours and a family of
values.  These pairs are carried along maps of tuples by carrying both.

## Main definitions and results

* `SatakeTheory.coloursAt`: the colours of the objects over a tuple.
* `SatakeTheory.IsPair`: the family with given colours and given value.
* `SatakeTheory.exists_isPair`, `SatakeTheory.IsPair.unique`, `SatakeTheory.IsPair.of_carries`,
  `SatakeTheory.IsPair.carries`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsTheory

namespace SatakeTheory

variable {A R K : SSet.{u + 1}} {q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {qR : R ⟶ nerve FactorisationOperad.{u + 1}} {colours : A ⟶ R}
  (hcol : colours ≫ qR = q ≫ nerveMap algebraPart)

/-- The colours of the objects over a tuple. -/
noncomputable def coloursAt (X : HeckeActionOperad.{u + 1}) :
    (fibre q (nerveEquiv.symm X) : SSet) ⟶ fibre qR (nerveEquiv.symm X.points) :=
  colourMap hcol (nerveEquiv.symm X)

theorem coloursAt_ι (X : HeckeActionOperad.{u + 1}) :
    coloursAt hcol X ≫ (fibre qR (nerveEquiv.symm X.points)).ι = (fibre q _).ι ≫ colours :=
  colourMap_ι hcol _

variable {X Y M N : HeckeActionOperad.{u + 1}} {φ : X ⟶ M} {ψ : Y ⟶ N} {f : X ⟶ Y}

/-- **The colours of a carried family are the carried colours.** -/
theorem Carries.comp_coloursAt
    (hc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge qR (colours.app _ e))
    {a : K ⟶ (fibre q (nerveEquiv.symm X) : SSet)} {b : K ⟶ (fibre q (nerveEquiv.symm Y) : SSet)}
    (h : Carries q f a b) :
    Carries qR (Hom.points f) (a ≫ coloursAt hcol X) (b ≫ coloursAt hcol Y) := by
  obtain ⟨h, ⟨hp, hk⟩, h₀, h₁⟩ := h
  refine ⟨h ≫ colours, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, hcol, ← Category.assoc, hp, Category.assoc, yonedaEquiv_symm_comp,
      nerveMap_edgeMk]
    rfl
  · rw [← Category.assoc, yonedaEquiv_comp]
    exact hc _ (hk k)
  · rw [← Category.assoc, h₀, Category.assoc, Category.assoc, coloursAt_ι]
  · rw [← Category.assoc, h₁, Category.assoc, Category.assoc, coloursAt_ι]

/-- The family `g` over `X` has the colours `c` and its value along `φ` is `m`. -/
def IsPair (φ : X ⟶ M) (c : K ⟶ (fibre qR (nerveEquiv.symm X.points) : SSet))
    (m : K ⟶ (fibre q (nerveEquiv.symm M) : SSet))
    (g : K ⟶ (fibre q (nerveEquiv.symm X) : SSet)) : Prop :=
  AreNaturallyEquivalent (g ≫ coloursAt hcol X) c ∧ Carries q φ g m

variable {c : K ⟶ (fibre qR (nerveEquiv.symm X.points) : SSet)}
  {m : K ⟶ (fibre q (nerveEquiv.symm M) : SSet)}
  {g g' : K ⟶ (fibre q (nerveEquiv.symm X) : SSet)}

/-- **Every pair comes from a family.** -/
theorem exists_isPair (hq : IsCoCartesianFibration q) (hqR : InnerFibration qR)
    (hφ : IdentifiesFibre hcol φ) (c : K ⟶ (fibre qR (nerveEquiv.symm X.points) : SSet))
    (m : K ⟶ (fibre q (nerveEquiv.symm M) : SSet)) : ∃ g, IsPair hcol φ c m g := by
  obtain ⟨F, hF, -, -, G, -, hG⟩ := hφ
  have := hq.1
  have : Quasicategory (fibre q (nerveEquiv.symm M) : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fibre _ _
  have : Quasicategory (fibre qR (nerveEquiv.symm X.points) : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fibre _ _
  let c₀ : K ⟶ colourFibre qR X := c
  have h := hG.comp_left (lift c₀ m)
  rw [← Category.assoc, Category.comp_id] at h
  have h₁ := h.comp_right (fst _ _)
  have h₂ := h.comp_right (snd _ _)
  rw [Category.assoc, lift_fst, lift_fst] at h₁
  rw [Category.assoc, lift_snd, lift_snd] at h₂
  exact ⟨lift c₀ m ≫ G, h₁, (carries_comp hF _).of_target h₂⟩

variable {hcol}

/-- **A family is determined by its pair.** -/
theorem IsPair.unique (hq : IsCoCartesianFibration q) (hqR : InnerFibration qR)
    (hφ : IdentifiesFibre hcol φ) (h : IsPair hcol φ c m g) (h' : IsPair hcol φ c m g') :
    AreNaturallyEquivalent g g' := by
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (nerve.edgeMk φ)
  have := hq.1
  have : Quasicategory (fibre q (nerveEquiv.symm M) : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fibre _ _
  have : Quasicategory (fibre qR (nerveEquiv.symm X.points) : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fibre _ _
  exact hφ.detectsBy hq hqR K g g' F hF (h.1.trans h'.1.symm)
    (((carries_comp hF g).unique hq h.2).trans ((carries_comp hF g').unique hq h'.2).symm)

/-- A carried family is the pair of the carried colours and of its value. -/
theorem Carries.isPair (hq : IsCoCartesianFibration q) (hqR : IsCoCartesianFibration qR)
    (hc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge qR (colours.app _ e))
    {b : K ⟶ (fibre q (nerveEquiv.symm Y) : SSet)}
    {c' : K ⟶ (fibre qR (nerveEquiv.symm Y.points) : SSet)}
    {n : K ⟶ (fibre q (nerveEquiv.symm N) : SSet)} (h : Carries q f g b)
    (hcc : Carries qR (Hom.points f) c c') (hg : AreNaturallyEquivalent (g ≫ coloursAt hcol X) c)
    (hn : Carries q (f ≫ ψ) g n) : IsPair hcol ψ c' n b := by
  have := hqR.1
  exact ⟨(h.comp_coloursAt hcol hc).unique hqR (hcc.of_source hg), h.right_of_comp hq hn⟩

/-- **Pairs are carried along by carrying both parts.** -/
theorem IsPair.carries (hq : IsCoCartesianFibration q) (hqR : IsCoCartesianFibration qR)
    (hc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge qR (colours.app _ e))
    (hψ : IdentifiesFibre hcol ψ) {b : K ⟶ (fibre q (nerveEquiv.symm Y) : SSet)}
    {c' : K ⟶ (fibre qR (nerveEquiv.symm Y.points) : SSet)} {l : M ⟶ N} (e : f ≫ ψ = φ ≫ l)
    {n : K ⟶ (fibre q (nerveEquiv.symm N) : SSet)} (h : IsPair hcol φ c m g)
    (h' : IsPair hcol ψ c' n b) (hcc : Carries qR (Hom.points f) c c') (hm : Carries q l m n) :
    Carries q f g b := by
  have := hq.1
  obtain ⟨b', hb⟩ := exists_carries hq f g
  exact hb.of_target ((hb.isPair hq hqR hc hcc h.1 (e ▸ h.2.comp hm)).unique hq hqR.1 hψ h')

end SatakeTheory
