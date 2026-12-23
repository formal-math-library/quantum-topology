import Canon.Bridge.Proofs.InfinityCat.SectionsFullyFaithfulFibrewise
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.LanglandsSpectral.TORI.StrictInverse

/-!
# Maps of families through the image of a fibrewise fully faithful map

Let `b : B ⟶ F` be a map of coCartesian fibrations over `S` that preserves coCartesian edges and
is fully faithful on every fibre.  Then `b` is an equivalence onto the full subfamily of the
objects that are equivalent in their fibres to its values.  So a map `a : A ⟶ F` with values in
this subfamily is, up to natural equivalence over `S`, a map `Φ : A ⟶ B` followed by `b`.  Edges
that `a` carries to coCartesian edges are carried to such edges by `Φ`.

## Main results

* `SatakeTheory.Tori.exists_isEquivalence_fibrewiseImage`: the equivalence onto the image.
* `SatakeTheory.Tori.exists_map_through_fibrewiseImage`: the map through the image.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  LanglandsSpectral
open SSet hiding fullSubcomplex IsFullyFaithful IsIsofibration quasicategory_fullSubcomplex

namespace SatakeTheory.Tori

variable {A B F K S : SSet.{u}} {q : F ⟶ S} {p : B ⟶ S} {a : A ⟶ F} {b : B ⟶ F}

/-- **A fibrewise fully faithful map of coCartesian fibrations is an equivalence onto its
fibrewise image.** -/
theorem exists_isEquivalence_fibrewiseImage [Quasicategory S] (hbp : b ≫ q = p)
    (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration p)
    (hb : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (b.app _ e))
    (hff : ∀ s, IsFullyFaithful (fibreMap b hbp s)) :
    ∃ b' : B ⟶ (fullSubcomplex F (fibrewiseImage q b) : SSet.{u}),
      b' ≫ (fullSubcomplex F (fibrewiseImage q b)).ι = b ∧ IsEquivalence b' := by
  subst hbp
  have := hq.1
  have := hp.1
  let P := fibrewiseImage q b
  have hP : IsPushforwardClosed q P := isPushforwardClosed_fibrewiseImage hq hp hb
  have hbP : ∀ z, b.app _ z ∈ P := fun z =>
    ⟨(b ≫ q).app _ z, ⟨b.app _ z, (vertex_mem_fibre_iff _ _ _).2 rfl⟩,
      ⟨z, (vertex_mem_fibre_iff _ _ _).2 rfl⟩, rfl, ⟨Iso.refl _⟩⟩
  let b' : B ⟶ (fullSubcomplex F P : SSet.{u}) := Subcomplex.lift b (range_le_fullSubcomplex b hbP)
  have hq' := isCoCartesianFibration_fullSubfamily hq hP
  refine ⟨b', rfl, isEquivalence_of_fibrewise hq' (F := b') hp
    (fun e he => isCoCartesianEdge_fullSubcomplex_ι_comp q P _ (hb e he)) fun s => ?_⟩
  have := hq'.1
  have := quasicategory_fibre q s
  have := quasicategory_fibre (b ≫ q) s
  have := quasicategory_fibre ((fullSubcomplex F P).ι ≫ q) s
  let Q : Set ((fibre q s : SSet.{u}) _⦋0⦌) := {x | x.1 ∈ P}
  have := quasicategory_fullSubcomplex Q
  obtain ⟨θ, hθ, hθ'⟩ := exists_isIso_fibre_fullSubfamily q P s
  let M := fibreMap b (rfl : b ≫ q = b ≫ q) s
  let G : (fibre (b ≫ q) s : SSet.{u}) ⟶ (fullSubcomplex (fibre q s : SSet.{u}) Q : SSet.{u}) :=
    Subcomplex.lift M (range_le_fullSubcomplex M fun x => hbP x.1)
  have hG : fibreMap b' (rfl : b' ≫ (fullSubcomplex F P).ι ≫ q = _) s ≫ θ = G :=
    (cancel_mono (fullSubcomplex _ Q).ι).1 ((cancel_mono (fibre q s).ι).1
      (congrArg (fibreMap b' (rfl : b' ≫ (fullSubcomplex F P).ι ≫ q = _) s ≫ ·) hθ'))
  refine (isEquivalence_of_isIso_map θ).of_comp_right (hG ▸
    (isEquivalence_of_isFullyFaithful_of_essSurj (F := G) ?_ fun d => ?_))
  · exact (FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat G).1
      (isFullyFaithful_of_comp_fullInclusion (isFullInclusion_infinityCat_fullSubcomplex Q)
        ((FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat M).2 (hff s)))
  obtain ⟨s', y, x, hy, hi⟩ := (vertex_mem_fullSubcomplex_iff (P := Q) _).1 d.2
  obtain rfl : s' = s := ((vertex_mem_fibre_iff _ _ _).1 y.2).symm.trans
    ((congrArg (q.app _) hy).trans ((vertex_mem_fibre_iff _ _ _).1 d.1.2))
  obtain rfl : y = d.1 := Subtype.ext hy
  obtain ⟨i⟩ := vertexIso_fullSubcomplex (a := G.app _ x) (b := d) hi
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
  exact ⟨x, e, he⟩

/-- **A map with values in the image of a fibrewise fully faithful map of coCartesian fibrations
factors through it**, strictly over the target of an isofibration `r` on its source, and carries
to coCartesian edges the edges that the given map carries to such edges. -/
theorem exists_map_through_fibrewiseImage [Quasicategory S] (hbp : b ≫ q = p)
    (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration p)
    (hb : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (b.app _ e))
    (hff : ∀ s, IsFullyFaithful (fibreMap b hbp s)) {r : B ⟶ K} {r' : F ⟶ K} {ρ : K ⟶ S}
    (hr : IsIsofibration r) (hbr : b ≫ r' = r) (hρ : r' ≫ ρ = q)
    (ha : ∀ x, a.app _ x ∈ fibrewiseImage q b) :
    ∃ Φ : A ⟶ B, Φ ≫ r = a ≫ r' ∧ AreNaturallyEquivalentOver q (Φ ≫ b) a ∧
      ∀ e, IsCoCartesianEdge q (a.app _ e) → IsCoCartesianEdge p (Φ.app _ e) := by
  obtain ⟨b', hb', hbe⟩ := exists_isEquivalence_fibrewiseImage hbp hq hp hb hff
  subst hbp
  have hP := isPushforwardClosed_fibrewiseImage hq hp hb
  let i := (fullSubcomplex F (fibrewiseImage q b)).ι
  have hq' := isCoCartesianFibration_fullSubfamily hq hP
  have := hq.1
  have := hp.1
  have := hq'.1
  obtain ⟨G, hG, ⟨-, g, hg, hGg, -⟩, hbG⟩ := exists_strict_isEquivalenceOver (q := i ≫ q)
    (s := i ≫ r') hr (isIsofibration_of_isCoCartesianFibration hp)
    (by rw [← hbr, Category.assoc, hρ]) (by rw [Category.assoc, hρ]) hbe
    ((Category.assoc _ _ _).symm.trans ((hb' =≫ r').trans hbr))
  have hgb : AreNaturallyEquivalentOver (i ≫ q) g b' := by
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right g hg hbG
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left b' hGg
    rw [Category.id_comp, Category.assoc] at h₁
    rw [Category.comp_id] at h₂
    exact CatTransfer.areNaturallyEquivalentOver_symm hq'
      (CatTransfer.areNaturallyEquivalentOver_trans hq' h₂ h₁)
  have hGb : AreNaturallyEquivalentOver (i ≫ q) (G ≫ b') (𝟙 _) :=
    CatTransfer.areNaturallyEquivalentOver_symm hq' (CatTransfer.areNaturallyEquivalentOver_trans
      hq' hGg (CatTransfer.areNaturallyEquivalentOver_comp_left G hgb))
  let a' : A ⟶ (fullSubcomplex F (fibrewiseImage q b) : SSet.{u}) :=
    Subcomplex.lift a (range_le_fullSubcomplex a ha)
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left a' hGb
  rw [Category.comp_id] at h
  refine ⟨a' ≫ G, ?_, ?_, fun e he => ?_⟩
  · rw [Category.assoc, hG]
    rfl
  · have := CatTransfer.areNaturallyEquivalentOver_comp_right i rfl h
    simp only [Category.assoc, i, hb'] at this
    rw [Category.assoc]
    exact this
  · refine hbe.isCoCartesianEdge_of_map (s := i ≫ q)
      ((Category.assoc _ _ _).symm.trans (hb' =≫ q)) hp hq' (fun e he => ?_) _
      ((CatTransfer.isCoCartesianEdge_app_iff hq' h e).2
        (isCoCartesianEdge_fullSubcomplex_ι_comp q _ _ he))
    refine isCoCartesianEdge_fullSubcomplex_ι_comp q _ _ ?_
    have := hb e he
    rwa [← hb'] at this

end SatakeTheory.Tori
