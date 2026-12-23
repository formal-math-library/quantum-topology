/-
The non-elliptic A2 webs are a basis of every web space.
-/
import Canon.Lemmas.Skein.Spider.A2.LeadingState
import Canon.Lemmas.Skein.Spider.A2.Strands
import Canon.Lemmas.Skein.Spider.A2.WebSpan
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The web spaces of the A2 spider

Kuperberg defines the web space of a sign string as the space of formal combinations of the
non-elliptic webs, and rewrites the other webs by the loop, bigon and square rules.  In the spider
by generators and relations the non-elliptic webs are a basis of the morphisms out of the empty
string, for every parameter, roots of unity included.  So its web spaces are those of the source,
and the value of a web is the only combination of non-elliptic webs to which the rules reduce it.

## Main definitions

* `Skein.A2Layers.webCoord`: the state sum of a combination of webs.

## Main results

* `Skein.A2Layers.linearIndependent_basisWeb`: the non-elliptic webs are independent.
* `Skein.A2.exists_basis_basisWeb`: they are a basis of the web space.
-/

noncomputable section

namespace Skein

open CategoryTheory MonoidalCategory Finsupp PresentedBicategory PlanarWebSignature

variable {K : Type*} [CommRing K] (v : Kˣ) (s : List A2.signature.Colour)

namespace A2Layers

/-- The state sum of a combination of webs from the empty word. -/
def webCoord : ((⟨[]⟩ : A2.Spider v) ⟶ ⟨s⟩) →ₗ[K] (List End →₀ K) :=
  Submodule.liftQ _ (((stateOp (strands v).loc).flip (single [] 1)).comp (webSpan K [] s).subtype)
    fun _ hm => (strands v).stateOp_eq_zero
      (fun _ _ _ _ hρ hρc _ hσ => stateOp_eq_zero_of_relation v hρ hρc hσ) hm
      (single_mem_supported K 1 .nil)

/-- The state sum of a web. -/
theorem webCoord_ofWebClass (c : A2.signature.WebClass [] s) :
    webCoord v s (PlanarWebCategory.ofWebClass (rel := A2.relations v) (s := ⟨[]⟩) (t := ⟨s⟩) c) =
      webState v c := by
  induction c using Quot.ind with
  | mk d => exact stateOp_layerProd v d.2 .nil

/-- The non-elliptic webs are independent. -/
theorem linearIndependent_basisWeb : LinearIndependent K (A2.basisWeb v (s := s)) := by
  refine LinearIndependent.of_comp (webCoord v s) ?_
  convert linearIndependent_webState v (s := s) using 1
  exact funext fun c => webCoord_ofWebClass v s c.1

end A2Layers

/-- The web space of a sign string in Kuperberg's A2 spider has the non-elliptic webs with these
ends as a basis, for every parameter. -/
theorem A2.exists_basis_basisWeb :
    ∃ b : Module.Basis {c : A2.signature.WebClass [] s // A2.IsNonElliptic c} K
      (𝟙_ (A2.Spider v) ⟶ ⟨s⟩), ∀ c, b c = A2.basisWeb v c :=
  ⟨.mk (A2Layers.linearIndependent_basisWeb v s) (A2Layers.span_basisWeb v s).ge,
    fun c => Module.Basis.mk_apply _ _ c⟩

end Skein
