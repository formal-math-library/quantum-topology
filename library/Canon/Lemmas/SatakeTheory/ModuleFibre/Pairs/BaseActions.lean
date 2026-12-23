import Canon.Lemmas.SatakeTheory.ModuleFibre.BaseActions
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.ColourPairs

/-!
# Base colours act after Hecke colours

In a family over the operators of Hecke actions whose objects are pairs of colours and a module, the
value of the tensor product of a base colour and a Hecke colour is that of the base colour on the
value of the Hecke colour.

## Main results

* `SatakeTheory.IsPair.carries_comp`: transport in two steps.
* `SatakeTheory.ModuleFibre.carries_baseAction`: the base colour acts last.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsTheory

namespace SatakeTheory

variable {A R K : SSet.{u + 1}} {q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {qR : R ⟶ nerve FactorisationOperad.{u + 1}} {colours : A ⟶ R}
  {hcol : colours ≫ qR = q ≫ nerveMap algebraPart} (hq : IsCoCartesianFibration q)
  (hqR : IsCoCartesianFibration qR)
  (hc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge qR (colours.app _ e))

include hq hqR hc

/-- **Transport in two steps**: after the first one a family is the pair of its colours and of its
value. -/
theorem IsPair.carries_comp {X Y M N : HeckeActionOperad.{u + 1}} {f : X ⟶ Y} {φ : X ⟶ M}
    {ψ : Y ⟶ N} (hψ : IdentifiesFibre hcol ψ)
    {c : K ⟶ (fibre qR (nerveEquiv.symm X.points) : SSet)}
    {m : K ⟶ (fibre q (nerveEquiv.symm M) : SSet)} {x : K ⟶ (fibre q (nerveEquiv.symm X) : SSet)}
    (h : IsPair hcol φ c m x) {c' : K ⟶ (fibre qR (nerveEquiv.symm Y.points) : SSet)}
    (hcc : Carries qR (Hom.points f) c c') {b : K ⟶ (fibre q (nerveEquiv.symm N) : SSet)}
    (hb : Carries q (f ≫ ψ) x b) {x' : K ⟶ (fibre q (nerveEquiv.symm Y) : SSet)}
    (h' : IsPair hcol ψ c' b x') : Carries q f x x' := by
  have := hq.1
  obtain ⟨x₁, hx₁⟩ := exists_carries hq f x
  exact hx₁.of_target ((hx₁.isPair hq hqR hc hcc h.1 hb).unique hq hqR.1 hψ h')

namespace ModuleFibre

omit hq hqR hc in
/-- A map of colours followed by forgetting them. -/
theorem ofPoints_id_comp_forgetColours {P Q : FactorisationOperad.{u + 1}} (f : P ⟶ Q) (s : ℕ) :
    ofPoints f (id : Fin s → Fin s) ≫ forgetColours Q s = forgetColours P s ≫ 𝟙 _ :=
  (ofPoints_comp_forgetColours f id).trans (congrArg (forgetColours P s ≫ ·)
    (Hom.ext_of rfl (funext fun i => Fin.elim0 i) (fun _ => rfl) rfl fun _ _ => Iff.rfl))

variable (hforget : ∀ (P : FactorisationOperad.{u + 1}) (s : ℕ),
    IdentifiesFibre hcol (forgetColours P s)) {n : ℕ}
  {m : K ⟶ (fibre q (nerveEquiv.symm (moduleObject 0)) : SSet)}

/-- Pairs are carried along maps of colours. -/
theorem IsPair.carries_ofPoints {P Q : FactorisationOperad.{u + 1}}
    (hQ : IdentifiesFibre hcol (forgetColours Q 0)) {f : P ⟶ Q}
    {c : K ⟶ (fibre qR (nerveEquiv.symm P) : SSet)} {c' : K ⟶ (fibre qR (nerveEquiv.symm Q) : SSet)}
    (hcc : Carries qR f c c') {x : K ⟶ (fibre q (nerveEquiv.symm (withModule P 0)) : SSet)}
    (h : IsPair hcol (forgetColours P 0) c m x)
    {x' : K ⟶ (fibre q (nerveEquiv.symm (withModule Q 0)) : SSet)}
    (h' : IsPair hcol (forgetColours Q 0) c' m x') : Carries q (ofPoints f id) x x' := by
  have := hq.1
  exact h.carries hq hqR hc hQ (f := ofPoints f id) (ofPoints_id_comp_forgetColours f 0) h' hcc
    (.id m)

include hforget

/-- **The base colour acts last**: the value of the tensor product of a base colour and a Hecke
colour is that of the base colour on the value of the Hecke colour. -/
theorem carries_baseAction
    {d : K ⟶ (fibre qR (nerveEquiv.symm (baseBesideHecke.{u + 1} n)) : SSet)}
    {e : K ⟶ (fibre qR (nerveEquiv.symm (baseColour.{u + 1} n)) : SSet)}
    (he : Carries qR (keepBase n) d e)
    {v t : K ⟶ (fibre qR (nerveEquiv.symm (heckeObject.{u + 1} n).points) : SSet)}
    (hv : Carries qR (keepHecke n) d v) (ht : Carries qR (tensorBase n) d t)
    {xv xt : K ⟶ (fibre q (nerveEquiv.symm (withModule (heckeObject.{u + 1} n).points 0)) : SSet)}
    (hxv : IsPair hcol (forgetColours _ 0) v m xv) (hxt : IsPair hcol (forgetColours _ 0) t m xt)
    {b a : K ⟶ (fibre q (nerveEquiv.symm (moduleObject (n + 1))) : SSet)}
    (hb : Carries q (heckeMap n) xv b) (ha : Carries q (heckeMap n) xt a)
    {x : K ⟶ (fibre q (nerveEquiv.symm (withModule (baseColour.{u + 1} n) (n + 1))) : SSet)}
    (hx : IsPair hcol (forgetColours _ (n + 1)) e b x) : Carries q (baseAction n id) x a := by
  have := hq.1
  obtain ⟨g, hg⟩ := exists_isPair hcol hq hqR.1 (hforget (baseBesideHecke n) 0) d m
  have h₁ := (IsPair.carries_ofPoints hq hqR hc (hforget _ 0) hv hg hxv).comp hb
  have h₂ := (IsPair.carries_ofPoints hq hqR hc (hforget _ 0) ht hg hxt).comp ha
  rw [← actHecke_comp_forgetColours] at h₁
  rw [← actHecke_comp_baseAction] at h₂
  exact (hg.carries_comp hq hqR hc (f := actHecke n) (hforget _ _) he h₁ hx).right_of_comp hq h₂

end ModuleFibre

end SatakeTheory
