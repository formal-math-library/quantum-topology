import Canon.Lemmas.LanglandsSpectral.HK.GlobalChainPush
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.ActedSteps
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.DiscSquares
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.RatioSquares

/-!
# The ratio of a determinant line over the actions of a colour

An isomorphism on the Hecke stack that multiplies with the ratio of a determinant line over the
Hecke map of a colour does so over each action of the colour at labels of a module.

## Main results

* `SatakeTheory.HeckeTransport.IsRatioIso.colourAction`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open LanglandsTheory.Hecke DerivedGeometry
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence
open LanglandsStatement.FactorisationOperation (Label labelMap)
open LanglandsStatement.HeckeActionOperad

namespace SatakeTheory.HeckeTransport

/-- Maps of colours between equal operations. -/
theorem exists_colourMap {ρ : ModuleOperation.{u + 1}} {κ κ' τ τ' : ColourOperation.{u + 1}}
    (h : κ' = κ) (h' : τ' = τ) {t : κ ⟶ τ} {x : CrossMap ρ κ} {x' : CrossMap ρ κ'} (hx : HEq x' x)
    {y : CrossMap ρ τ} {y' : CrossMap ρ τ'} (hy : HEq y' y) (w : x.postcomp t = y) {ι : Type}
    {j : ι → Label (ColourOperation.toFactorisation.obj κ)}
    {j' : ι → Label (ColourOperation.toFactorisation.obj κ')} (hj : HEq j' j)
    {i : ι → Label (ColourOperation.toFactorisation.obj τ)}
    {i' : ι → Label (ColourOperation.toFactorisation.obj τ')} (hi : HEq i' i)
    (hl : ∀ a, labelMap (ColourOperation.toFactorisation.map t) (i a) = j a) :
    ∃ t' : κ' ⟶ τ', x'.postcomp t' = y' ∧
      ∀ a, labelMap (ColourOperation.toFactorisation.map t') (i' a) = j' a := by
  subst h h'
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hj
  obtain rfl := eq_of_heq hi
  exact ⟨t, w, hl⟩

theorem labelMap_toLabels (n s : ℕ) (i : Fin (n + 1)) :
    labelMap (ColourOperation.toFactorisation.map (toLabels.{u} n s)) i = i :=
  rfl

theorem labelMap_toNoLabels (n s : ℕ) (i : Fin (n + 1)) :
    labelMap (ColourOperation.toFactorisation.map (toNoLabels.{u} n s)) i = i :=
  rfl

theorem precomp_heq {ρ ρ' : ModuleOperation.{u + 1}} {τ τ' : ColourOperation.{u + 1}} (h : τ' = τ)
    {x : CrossMap ρ τ} {x' : CrossMap ρ τ'} (hx : HEq x' x) (g : ρ' ⟶ ρ) :
    HEq (x'.precomp g) (x.precomp g) := by
  subst h
  exact heq_of_eq (congrArg (fun y => CrossMap.precomp y g) (eq_of_heq hx))

section Chains

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A : GlobalChain.{u, u + 1} X (hopfGroup k H)} {B : ColourChain.{u, u + 1} X (hopfGroup k H)}
  {n s : ℕ}

omit [IsAlgClosed k] in
/-- The image of a chain on the curve under a map of operations. -/
theorem exists_pushed {ρ : ModuleOperation.{u + 1}} (p : A.operation ⟶ ρ) :
    ∃ (b : (curveFibre X (hopfGroup k H) ρ).obj) (m : A ⟶ b.1), IsIso (GlobalChain.Hom.map m) ∧
      GlobalChain.Hom.operation m ≫ eqToHom (operation_eq b) = p :=
  ⟨⟨LanglandsSpectral.GlobalChain.push A p (𝟙 A.algebra), rfl⟩,
    LanglandsSpectral.GlobalChain.toPush A p (𝟙 A.algebra), inferInstanceAs (IsIso (𝟙 A.algebra)),
      Category.comp_id _⟩

/-- The restriction of a chain on the curve to the disc of a colour. -/
theorem exists_restricted {κ : ColourOperation.{u + 1}} (q : CrossMap A.operation κ) :
    ∃ (B : ColourChain.{u, u + 1} X (hopfGroup k H)) (f : CrossChain A B),
      B.operation = κ ∧ IsIso f.map ∧ HEq f.operation q :=
  ⟨LanglandsSpectral.CrossChain.restrictChain A q (𝟙 A.algebra),
    LanglandsSpectral.CrossChain.toRestrict A q (𝟙 A.algebra), rfl,
      inferInstanceAs (IsIso (𝟙 A.algebra)), HEq.rfl⟩

omit [IsAlgClosed k] in
/-- The disc of a colour beside a module that gets labels has one run. -/
theorem exists_gainedRun (hB : B.operation = gainedColour.{u} n s) :
    ∃ (D : RootSet B.chain.operation)
      (j : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj B.operation)),
      HEq j (id : Fin (n + 1) → Fin (n + 1)) ∧ Set.range (fun i => B.label (j i)) = D.labels ∧
        ∀ E, E = D := by
  obtain ⟨τ, ⟨op, R, p, hp, tor, r, r₁, r₂⟩, e'⟩ := B
  change op = _ at e'
  change τ = _ at hB
  subst hB e'
  exact ⟨labelsRun n s, id, HEq.rfl, Set.range_id.trans labels_labelsRun.symm, eq_labelsRun⟩

omit [IsAlgClosed k] in
/-- The parts of a chain on the curve under a run. -/
theorem exists_isUnder (f : CrossChain A B) {D : RootSet B.chain.operation}
    {j : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj B.operation)}
    (hj : Set.range (fun i => B.label (j i)) = D.labels) :
    ∃ (d c : GlobalCut A.operation) (N : GlobalNode A.operation)
      (l : ULift.{u} (Fin (n + 1)) → Fin A.operation.tgt.size) (_ : d.1 ≤ N) (_ : c.1 ≤ N)
      (_ : N.punctured ⊆ Set.range l), IsUnder f.operation D j d c N l := by
  refine ⟨f.cut D.before rfl, f.cut D.after rfl,
    f.operation.lift (B.node (D.after.offPoints D.labels)),
    fun i => f.operation.labelMap (j i.down), CrossRuns.before_le f.operation D,
    CrossRuns.after_le f.operation D, ?_, ⟨rfl, rfl, le_rfl, le_rfl, fun _ => rfl⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, hi⟩ := hj.ge (B.mem_node_punctured.1 hx)
  obtain rfl := (CrossRuns.label_bijective B).1 hi
  exact ⟨⟨i⟩, rfl⟩

end Chains

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {n s s' : ℕ}

section Parts

variable {A A' : GlobalChain.{u, u + 1} X (hopfGroup k H)}
  {B B' : ColourChain.{u, u + 1} X (hopfGroup k H)} {d c : GlobalCut A.operation}
  {N : GlobalNode A.operation} {l : ULift.{u} (Fin (n + 1)) → Fin A.operation.tgt.size}
  {hd : d.1 ≤ N} {hc : c.1 ≤ N} {hl : N.punctured ⊆ Set.range l} {D : RootSet B.chain.operation}
  {j : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj B.operation)} {f : CrossChain A B}
  {hj : Set.range (fun i => B.label (j i)) = D.labels}
  {d₁ c₁ : GlobalCut A'.operation} {N₁ : GlobalNode A'.operation}
  {l₁ : ULift.{u} (Fin (n + 1)) → Fin A'.operation.tgt.size} {hd₁ : d₁.1 ≤ N₁} {hc₁ : c₁.1 ≤ N₁}
  {hl₁ : N₁.punctured ⊆ Set.range l₁} {D' : RootSet B'.chain.operation}
  {j' : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj B'.operation)}
  {f' : CrossChain A' B'} {hj' : Set.range (fun i => B'.label (j' i)) = D'.labels}
  {q : CrossMap A.operation (gainedColour.{u} n s)} {t : gainedColour.{u} n s ⟶ labelsColour n s'}
  {y : CrossMap A'.operation (labelsColour.{u} n s')}

/-- An isomorphism multiplies with the ratio at a chain when it does at its part. -/
theorem isRatioAt_iff_of_part (hχ : IsDetRatio χ) {φ : HeckeLineIso hH L n} [IsIso f.map]
    [IsIso f'.map] {g : A ⟶ A'} [IsIso (GlobalChain.Hom.map g)]
    (w : q.postcomp t = y.precomp (GlobalChain.Hom.operation g))
    (hB : B.operation = gainedColour.{u} n s) (hB' : B'.operation = labelsColour.{u} n s')
    (hf : HEq f.operation q) (hf' : HEq f'.operation y)
    (hj₀ : HEq j (id : Fin (n + 1) → Fin (n + 1))) (hj₀' : HEq j' (id : Fin (n + 1) → Fin (n + 1)))
    (ht : ∀ i : Fin (n + 1), labelMap (ColourOperation.toFactorisation.map t) i = i)
    (hD : ∀ E, E = D) (hu : IsUnder f.operation D j d c N l)
    (hu' : IsUnder f'.operation D' j' d₁ c₁ N₁ l₁) :
    IsRatioAt hH χ hd hc hl f hj φ hu ↔ IsRatioAt hH χ hd₁ hc₁ hl₁ f' hj' φ hu' := by
  obtain ⟨t', w', ej⟩ := exists_colourMap hB hB' hf (precomp_heq hB' hf' _) w hj₀ hj₀' ht
  obtain ⟨h, ⟨rfl, -, h₂⟩, -⟩ := LanglandsSpectral.CrossChain.existsUnique_factor t' f
    (f'.precomp g) (inv f.map ≫ (f'.precomp g).map) w' (IsIso.hom_inv_id_assoc _ _)
  exact isRatioAt_iff hH hχ hu hu' h₂ (hD (RootSet.comap _ D') ▸ RootSet.isComap_comap _ _) ej

end Parts

/-- **The ratio over the Hecke map is that over all actions** of its colour. -/
theorem IsRatioIso.colourAction (hχ : IsDetRatio χ) {φ : HeckeLineIso hH L n}
    (hφ : IsRatioIso hH χ φ (CoarseFunctor.isStep_heckeMap n) (toHeckeColour.{u} n) id)
    (e : Fin (n + 1) → Fin s) :
    IsRatioIso hH χ φ (isStep_colourAction.{u} e) (toColourPart.{u} e) id := by
  refine (isRatioIso_iff hH _).2 fun a B hB f hf ho D j hj₀ hj hu => ?_
  obtain ⟨A, g, q, p, hg, h₁, h₂⟩ := exists_actedChain (o := f.operation.postcomp (eqToHom hB)) a
    ((postcomp_eqToHom_heq _ _).trans ho)
  obtain ⟨B₀, f₀, hB₀, hf₀, hq⟩ := exists_restricted q
  obtain ⟨D₀, j₀, hj₁, hj₂, hD⟩ := exists_gainedRun hB₀
  obtain ⟨d, c, N, l, hd, hc, hl, hu₀⟩ := exists_isUnder f₀ hj₂
  obtain ⟨b, m, hm, rfl⟩ := exists_pushed p
  obtain ⟨B₁, f₁, D₁, j₁, hB₁, hf₁, ho₁, hj₃⟩ := exists_disc (toHeckeColour.{u} n) b
  obtain ⟨hj₄, hu₁⟩ := isColourRun_toHeckeColour.isUnder hB₁ (CoarseFunctor.isStep_heckeMap n) b ho₁
    D₁ hj₃
  have H₁ := (isRatioIso_iff hH _).1 hφ b B₁ hB₁ f₁ hf₁ ho₁ D₁ j₁ hj₃ hj₄ hu₁
  have h₃ := h₂.trans (Category.assoc (obj := InfinityCat.Operation toFinPtd.{u + 1}) _ _ _)
  have H₀ := (isRatioAt_iff_of_part hH (hd := hd) (hc := hc) (hl := hl) (hj := hj₂) hχ
    (y := (toHeckeColour n).precomp (eqToHom (operation_eq b))) h₃ hB₀ hB₁ hq
    (ho₁.trans (precomp_eqToHom_heq (operation_eq b) _).symm) hj₁ hj₃ (labelMap_toNoLabels n s) hD
    hu₀ hu₁).2 H₁
  exact (isRatioAt_iff_of_part hH hχ h₁ hB₀ hB hq (postcomp_eqToHom_heq _ _).symm hj₁ hj₀
    (labelMap_toLabels n s) hD hu₀ hu).1 H₀

end SatakeTheory.HeckeTransport

end
