/-
The web spaces of single strands are those of the whole G2 spider.
-/
import Canon.Lemmas.FurtherTheory.G2Spider.Subcategory

/-!
# Webs of single strands in the G2 spider

Kuperberg's list of relations speaks of webs of single and double strands.  On single strands the
library imposes only those of its relations that have no double strand.  When `q` is not a root of
unity, nothing is lost by this, and nothing is added: between words of single strands the webs
modulo these relations are the webs of both kinds modulo the whole list.

## Main results

* `Skein.G2.exists_linearEquiv_singleRelations`: the web spaces agree.
-/

open PresentedBicategory Skein.PlanarWebSignature Skein.PlanarWebCategory FurtherTheory.G2Spider

namespace Skein.G2

/-- When `q` is not a root of unity, the web space of two words of single strands modulo the
relations on webs of single strands is the web space of these words in the spider on both kinds of
strands: every web of single strands goes to itself. -/
theorem exists_linearEquiv_singleRelations {F : Type} [Field F] (q : Fˣ)
    (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (s t : List singleSignature.Colour) :
    ∃ e : WebHom (singleRelations q) s t ≃ₗ[F]
        WebHom (relations q) (singleWord s) (singleWord t),
      ∀ (m : singleSignature.Diagram F) (hm : m ∈ webSpan F s t),
        e (Hom₂.mk _ m hm) = Hom₂.mk _ (embedSingle m) (embedSingle_mem hm) := by
  obtain ⟨a, b, k, h⟩ := exists_inverses q hq
  have := inclusion_full q h.left h.right
  have := h.inclusion_faithful
  have hf : IsLinearMap F (includeHom q s t) :=
    { map_add := fun x y => by
        obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk x
        obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk y
        have h := map_add (embedSingle (K := F)) m n
        exact (Hom₂.mk_congr h).trans (Hom₂.mk_add _ _)
      map_smul := fun c x => by
        obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk x
        have h := map_smul (embedSingle (K := F)) c m
        exact (Hom₂.mk_congr h).trans (Hom₂.mk_smul _ _) }
  have hi (x y : Spider q) : Function.Injective (includeHom q x.word y.word) :=
    (inclusion q).map_injective
  have hs (x y : Spider q) : Function.Surjective (includeHom q x.word y.word) :=
    (inclusion q).map_surjective
  exact ⟨.ofBijective hf.mk' ⟨hi ⟨s⟩ ⟨t⟩, hs ⟨s⟩ ⟨t⟩⟩, fun m hm => rfl⟩

end Skein.G2
