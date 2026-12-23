import Canon.Lemmas.LanglandsSpectral.LS.GroupRestriction
import Canon.Lemmas.SatakeTheory.Tori.BundleCoordinates

/-!
# Maps of torsors along a map of groups

Every torsor maps to one of another group along a homomorphism, and maps of torsors over changes of
base extend to the targets in exactly one way.

## Main definitions

* `MainEquivalence.mapAlong`: the extension of a map of torsors.

## Main results

* `MainEquivalence.exists_torsorMapAlong`, `MainEquivalence.hom_ext_along`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor LanglandsSpectral

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {Y Y' Z : Over (Spec (CommRingCat.of k))}

variable (φ) in
/-- Every torsor maps to an induced one. -/
theorem exists_torsorMapAlong [Algebra.FiniteType k H₂]
    (E : SchemeTorsor ((Spec (CommRingCat.of H₁)).asOver (Spec (CommRingCat.of k))) Y) :
    ∃ F : SchemeTorsor ((Spec (CommRingCat.of H₂)).asOver (Spec (CommRingCat.of k))) Y,
      Nonempty (TorsorMapAlong φ E F) := by
  have : IsAffineHom ((Spec (CommRingCat.of H₂)).asOver (Spec (CommRingCat.of k))).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have := SatakeTheory.Tori.flat_hopfGroup k H₂
  have := SatakeTheory.Tori.locallyOfFinitePresentation_hopfGroup k H₂
  have := HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec φ
  obtain ⟨F, t, h₁, h₂⟩ := E.exists_induced_of_monHom (algHomEquivSpec (φ : H₂ →ₐ[k] H₁))
  exact ⟨F, ⟨⟨t, h₁, h₂⟩⟩⟩

variable {f : Y' ⟶ Y}
  {P' : SchemeTorsor ((Spec (CommRingCat.of H₁)).asOver (Spec (CommRingCat.of k))) Y}
  {P : SchemeTorsor ((Spec (CommRingCat.of H₂)).asOver (Spec (CommRingCat.of k))) Y}
  {Q' : SchemeTorsor ((Spec (CommRingCat.of H₁)).asOver (Spec (CommRingCat.of k))) Y'}
  {Q : SchemeTorsor ((Spec (CommRingCat.of H₂)).asOver (Spec (CommRingCat.of k))) Y'}

/-- A map of torsors extends to the induced torsors in exactly one way. -/
theorem existsUnique_mapAlong (v : TorsorMapAlong φ Q' Q) (w : TorsorMapAlong φ P' P)
    (m : MapOver f Q' P') : ∃! n : MapOver f Q P, v.hom ≫ n.hom = m.hom ≫ w.hom := by
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, hu⟩ := existsUnique_induced_desc (algHomEquivSpec (φ : H₂ →ₐ[k] H₁))
    v.hom v.hom_proj v.act_hom (q := f) (F := P) (m.hom ≫ w.hom)
    (by rw [Category.assoc, w.hom_proj, m.isPullback.w])
    (by
      rw [reassoc_of% m.act_hom, w.act_hom, comp_lift_assoc]
      simp)
  exact ⟨⟨θ, isPullback_of_equivariant θ h₂ h₃, h₃⟩, h₁,
    fun θ' h => MapOver.ext (hu θ'.hom ⟨h, θ'.isPullback.w, θ'.act_hom⟩)⟩

/-- The extension of a map of torsors to the induced torsors. -/
def mapAlong (v : TorsorMapAlong φ Q' Q) (w : TorsorMapAlong φ P' P) (m : MapOver f Q' P') :
    MapOver f Q P :=
  (existsUnique_mapAlong v w m).choose

@[reassoc]
theorem hom_mapAlong (v : TorsorMapAlong φ Q' Q) (w : TorsorMapAlong φ P' P) (m : MapOver f Q' P') :
    v.hom ≫ (mapAlong v w m).hom = m.hom ≫ w.hom :=
  (existsUnique_mapAlong v w m).choose_spec.1

/-- Maps out of an induced torsor are determined on the torsor. -/
theorem hom_ext_along (v : TorsorMapAlong φ Q' Q) {f g : Y' ⟶ Y} {m : MapOver f Q P}
    {n : MapOver g Q P} (h : v.hom ≫ m.hom = v.hom ≫ n.hom) : m.hom = n.hom := by
  obtain rfl : f = g := Q'.cancel_proj (by
    rw [← v.hom_proj, Category.assoc, Category.assoc, ← m.isPullback.w, ← n.isPullback.w,
      reassoc_of% h])
  exact (existsUnique_induced_desc (algHomEquivSpec (φ : H₂ →ₐ[k] H₁)) v.hom v.hom_proj v.act_hom
    (q := f) (F := P) (v.hom ≫ n.hom)
    (by rw [Category.assoc, n.isPullback.w, ← Category.assoc, v.hom_proj])
    (by rw [reassoc_of% v.act_hom, n.act_hom, comp_lift_assoc]; simp)).unique
      ⟨h, m.isPullback.w, m.act_hom⟩ ⟨rfl, n.isPullback.w, n.act_hom⟩

/-- Maps along which two composites agree agree after extension. -/
theorem comp_eq_comp_along {Z' : Over (Spec (CommRingCat.of k))}
    {R' : SchemeTorsor ((Spec (CommRingCat.of H₁)).asOver (Spec (CommRingCat.of k))) Z}
    {R : SchemeTorsor ((Spec (CommRingCat.of H₂)).asOver (Spec (CommRingCat.of k))) Z}
    {S' : SchemeTorsor ((Spec (CommRingCat.of H₁)).asOver (Spec (CommRingCat.of k))) Z'}
    {S : SchemeTorsor ((Spec (CommRingCat.of H₂)).asOver (Spec (CommRingCat.of k))) Z'}
    (v : TorsorMapAlong φ Q' Q) (w : TorsorMapAlong φ P' P) (r : TorsorMapAlong φ R' R)
    (s : TorsorMapAlong φ S' S) {p : Y' ⟶ Z} {q : Z ⟶ Y} {p' : Y' ⟶ Z'} {q' : Z' ⟶ Y}
    {a : MapOver p Q' R'} {b : MapOver q R' P'} {c : MapOver p' Q' S'} {d : MapOver q' S' P'}
    {a₁ : MapOver p Q R} {b₁ : MapOver q R P} {c₁ : MapOver p' Q S} {d₁ : MapOver q' S P}
    (ha : v.hom ≫ a₁.hom = a.hom ≫ r.hom) (hb : r.hom ≫ b₁.hom = b.hom ≫ w.hom)
    (hc : v.hom ≫ c₁.hom = c.hom ≫ s.hom) (hd : s.hom ≫ d₁.hom = d.hom ≫ w.hom)
    (h : a.hom ≫ b.hom = c.hom ≫ d.hom) : a₁.hom ≫ b₁.hom = c₁.hom ≫ d₁.hom :=
  hom_ext_along v (m := a₁.comp b₁) (n := c₁.comp d₁) (by
    change v.hom ≫ a₁.hom ≫ b₁.hom = v.hom ≫ c₁.hom ≫ d₁.hom
    rw [reassoc_of% ha, reassoc_of% hc, hb, hd, reassoc_of% h])

/-- The identity extends to the identity. -/
theorem hom_mapAlong_of_eq_id (w : TorsorMapAlong φ P' P) {g : Y ⟶ Y} (m : MapOver g P' P')
    (h : m.hom = 𝟙 _) : (mapAlong w w m).hom = 𝟙 _ :=
  hom_ext_along w (n := MapOver.idMap P rfl)
    (by rw [hom_mapAlong, h, MapOver.idMap_hom, Category.id_comp, Category.comp_id])

/-- Composites extend to composites. -/
theorem hom_mapAlong_comp
    {R' : SchemeTorsor ((Spec (CommRingCat.of H₁)).asOver (Spec (CommRingCat.of k))) Z}
    {R : SchemeTorsor ((Spec (CommRingCat.of H₂)).asOver (Spec (CommRingCat.of k))) Z}
    (u : TorsorMapAlong φ R' R) (v : TorsorMapAlong φ Q' Q) (w : TorsorMapAlong φ P' P)
    {g : Z ⟶ Y'} {r : Z ⟶ Y} {a : MapOver g R' Q'} {b : MapOver f Q' P'} {c : MapOver r R' P'}
    (h : a.hom ≫ b.hom = c.hom) :
    (mapAlong u v a).hom ≫ (mapAlong v w b).hom = (mapAlong u w c).hom :=
  hom_ext_along u (m := (mapAlong u v a).comp (mapAlong v w b)) (n := mapAlong u w c) (by
    change u.hom ≫ (mapAlong u v a).hom ≫ (mapAlong v w b).hom = _
    rw [hom_mapAlong_assoc, hom_mapAlong, hom_mapAlong, reassoc_of% h])

end MainEquivalence

end
