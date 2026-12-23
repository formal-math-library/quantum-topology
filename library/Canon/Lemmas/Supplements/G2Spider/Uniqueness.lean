import Canon.Lemmas.FurtherNotions.G2Spider.Extension
import Canon.Lemmas.FurtherNotions.G2Spider.FaceValues

/-!
# Functors on G2 webs of both kinds of strands are isomorphic

Two functors are isomorphic as soon as they are so on a full subcategory of whose objects all others
are retracts, up to what the two functors identify.  In the G2 spider the words of single strands
are such a subcategory, so over `ℂ(q)` any two interpretations of the webs of both kinds of strands
are isomorphic: the choice of the pairings, of the invariants at the vertices and of the values on
strands does not matter.

## Main results

* `Supplements.G2Spider.nonempty_iso_of_retract`: the criterion.
* `Supplements.G2Spider.nonempty_iso`: the interpretations are isomorphic.
-/

open CategoryTheory QuantumGroup

namespace Supplements.G2Spider

/-- Let every object be a retract of one in the image of a full functor `I`, up to what two functors
identify.  Then the two functors are isomorphic if their composites with `I` are. -/
theorem nonempty_iso_of_retract {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (I : A ⥤ B) [I.Full] {F G : B ⥤ D}
    (h : ∀ b, ∃ (a : A) (i : b ⟶ I.obj a) (r : I.obj a ⟶ b),
      F.map (i ≫ r) = 𝟙 _ ∧ G.map (i ≫ r) = 𝟙 _)
    (e : I ⋙ F ≅ I ⋙ G) : Nonempty (F ≅ G) := by
  choose a i r hF hG using h
  have nat {x y : A} (f : I.obj x ⟶ I.obj y) {d : D} (z : G.obj (I.obj y) ⟶ d) :
      e.hom.app x ≫ G.map f ≫ z = F.map f ≫ e.hom.app y ≫ z := by
    obtain ⟨f, rfl⟩ := I.map_surjective f
    exact (e.hom.naturality_assoc f z).symm
  have hom_inv {x : A} {d : D} (z : F.obj (I.obj x) ⟶ d) :
      e.hom.app x ≫ e.inv.app x ≫ z = z := e.hom_inv_id_app_assoc x z
  have inv_hom {x : A} {d : D} (z : G.obj (I.obj x) ⟶ d) :
      e.inv.app x ≫ e.hom.app x ≫ z = z := e.inv_hom_id_app_assoc x z
  simp only [Functor.map_comp] at hF hG
  refine ⟨NatIso.ofComponents (fun b => ⟨F.map (i b) ≫ e.hom.app (a b) ≫ G.map (r b),
    G.map (i b) ≫ e.inv.app (a b) ≫ F.map (r b), ?_, ?_⟩) fun {b c} g => ?_⟩
  · have h := nat (r b ≫ i b) (e.inv.app (a b) ≫ F.map (r b))
    simp only [Functor.map_comp, Category.assoc, hom_inv, hF, Category.comp_id] at h ⊢
    rw [h, hF]
  · have h := nat (r b ≫ i b) (G.map (r b))
    simp only [Functor.map_comp, Category.assoc, hG, Category.comp_id] at h ⊢
    rw [← h, inv_hom, hG]
  · have h := nat (r b ≫ g ≫ i c) (G.map (r c))
    simp only [Functor.map_comp, Category.assoc, hG, Category.comp_id] at h ⊢
    rw [h, reassoc_of% hF b]

/-- Over `ℂ(q)` any two interpretations on webs of both kinds of strands are isomorphic. -/
theorem nonempty_iso (Φ Ψ : Skein.G2.SpiderFunctor (genericParameter ℂ) Skein.G2.signature) :
    Nonempty (Φ.functor ≅ Ψ.functor) := by
  obtain ⟨a, b, k, h⟩ := FurtherTheory.G2Spider.exists_inverses (genericParameter ℂ) Fact.out
  have := FurtherTheory.G2Spider.inclusion_full (genericParameter ℂ) h.left h.right
  obtain ⟨e⟩ := FurtherNotions.G2Spider.nonempty_iso (FurtherNotions.G2Spider.restrict Φ)
    (FurtherNotions.G2Spider.restrict Ψ)
  refine nonempty_iso_of_retract (FurtherTheory.G2Spider.inclusion (genericParameter ℂ))
    (fun x => ?_) e
  obtain ⟨s, ⟨r⟩⟩ := FurtherNotions.G2Spider.nonempty_retract h x.word
  let T := FurtherTheory.G2Spider.toSpider (genericParameter ℂ)
  obtain ⟨i, hi⟩ := T.map_surjective (X := x) r.i
  obtain ⟨p, hp⟩ := T.map_surjective (Y := x) r.r
  have hip : i ≫ p = 𝟙 x := T.map_injective <| (T.map_comp i p).trans <|
    (congrArg₂ (· ≫ ·) hi hp).trans (r.retract.trans (T.map_id x).symm)
  exact ⟨s, i, p, (congrArg Φ.functor.map hip).trans (Φ.functor.map_id x),
    (congrArg Ψ.functor.map hip).trans (Ψ.functor.map_id x)⟩

end Supplements.G2Spider
