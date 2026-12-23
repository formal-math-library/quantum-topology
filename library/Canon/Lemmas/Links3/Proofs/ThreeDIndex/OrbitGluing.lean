/-
Glued representatives of the tetrahedra of an equivariant layout.
-/
import Canon.Lemmas.SpineCalculus.Derived.PairedGluing
import Canon.Published3.Triangulation.OrbitGluing
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Quotient

/-!
# Quotients of equivariant layouts

The proof that the 3D index is invariant fills the cells of a hyperbolic manifold with tetrahedra,
flat ones among them, and glues representatives of the tetrahedra up to the group.  A layout may lay
several flat tetrahedra on the same four vertices and keeps them apart, while the official gluing
data `Published3.OrbitGluing` name a tetrahedron by its vertices.  The two notions agree exactly for
the layouts whose tetrahedra have different sets of vertices.

## Main result

* `Published3.Links.OrbitGluing.exists_orbitGluing_iff`
-/

open SpineCalculus SpineCalculus.Filling TuraevViro Hyperbolic Hyperbolic.SiteCells

namespace Published3.Links.OrbitGluing

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι] {S : Sites ι} {ρ : S.Action G}
  {L : Layout ι}

/-- The space glued from the representatives, with its triangulation. -/
def glued (O : L.OrbitData ρ) :
    GluedTetrahedra (GluedSpace O.side O.perm fun (_ : O.Tet) _ => False) where
  Tet := O.Tet
  Face := O.Face
  side := O.side
  perm := O.perm
  perm_apex := O.perm_apex
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := .refl _

theorem exists_side (O : L.OrbitData ρ) (s : O.Tet × Fin 4) :
    ∃ f : O.Face, s = O.side (f, false) ∨ s = O.side (f, true) :=
  exists_eq_side (glued O) s

theorem partner_first (O : L.OrbitData ρ) (f : O.Face) :
    (pairedGluing (glued O)).partner (O.side (f, false)) = O.side (f, true) :=
  otherSide_first (glued O) f

theorem partner_second (O : L.OrbitData ρ) (f : O.Face) :
    (pairedGluing (glued O)).partner (O.side (f, true)) = O.side (f, false) :=
  otherSide_second (glued O) f

theorem vertexMap_first (O : L.OrbitData ρ) (f : O.Face) :
    (pairedGluing (glued O)).vertexMap (O.side (f, false)) = O.perm f :=
  sideGluing_first (glued O) f

theorem vertexMap_second (O : L.OrbitData ρ) (f : O.Face) :
    (pairedGluing (glued O)).vertexMap (O.side (f, true)) = (O.perm f).symm :=
  sideGluing_second (glued O) f

/-- The sets of vertices of the tetrahedra of a layout. -/
def vertexSets (S : Sites ι) (L : Layout ι) : Set (Set ι) :=
  {t | ∃ u, L.IsTet S u ∧ (L.verts u : Set ι) = t}

/-- The vertices of a translate of a representative. -/
theorem range_smul_vertex (hE : L.IsEquivariant ρ) (O : L.OrbitData ρ) (g : G) (t : O.Tet) :
    Set.range (fun a => g • O.vertex t a) = L.verts (moveNode g (O.node t)) := by
  rw [← ((O.isNumbering t).smul hE (O.isTet t) g).image_eq, Finset.coe_image, Finset.coe_univ,
    Set.image_univ]

/-- The group element of a side: it moves the tetrahedron glued to the side next to it. -/
def sideElement (O : L.OrbitData ρ) (s : O.Tet × Fin 4) : G :=
  bif (O.side.symm s).2 then (O.deck (O.side.symm s).1)⁻¹ else O.deck (O.side.symm s).1

theorem sideElement_first (O : L.OrbitData ρ) (f : O.Face) :
    sideElement O (O.side (f, false)) = O.deck f := by
  simp [sideElement]

theorem sideElement_second (O : L.OrbitData ρ) (f : O.Face) :
    sideElement O (O.side (f, true)) = (O.deck f)⁻¹ := by
  simp [sideElement]

/-- The two tetrahedra at a face have different apexes, if no two have the same vertices. -/
theorem deck_smul_ne (hE : L.IsEquivariant ρ) (hL : IsLayout S L)
    (h : Set.InjOn L.verts {u | L.IsTet S u}) (O : L.OrbitData ρ) (f : O.Face) :
    O.deck f • O.vertex (O.side (f, true)).1 (O.side (f, true)).2 ≠
      O.vertex (O.side (f, false)).1 (O.side (f, false)).2 := by
  intro he
  have hne : O.node (O.side (f, false)).1 ≠
      moveNode (O.deck f) (O.node (O.side (f, true)).1) := by
    rcases O.mate f with h | h
    exacts [(hL.glued_spec h).1.2.2, (hL.glued_spec h).1.2.2.symm]
  refine hne (h (O.isTet _) (hE.isTet (O.isTet _) _).1 (Finset.coe_injective ?_))
  rw [← range_smul_vertex hE, ← (O.isNumbering _).image_eq, Finset.coe_image, Finset.coe_univ,
    Set.image_univ, ← (O.perm f).surjective.range_comp fun a => O.deck f • _]
  refine congrArg Set.range (funext fun c => ?_)
  by_cases hc : c = (O.side (f, false)).2
  · rw [hc, Function.comp_apply, O.perm_apex, he]
  · exact (O.vertex_glue f c hc).symm

/-- **Glued representatives.** The representatives of a layout, their numbered vertices, gluings and
group elements are official gluing data exactly when different tetrahedra of the layout have
different sets of vertices. -/
theorem exists_orbitGluing_iff (hE : L.IsEquivariant ρ) (hL : IsLayout S L) (O : L.OrbitData ρ) :
    (∃ D : OrbitGluing G (vertexSets S L) O.Tet, D.toTetrahedralGluing = pairedGluing (glued O) ∧
      (∀ t, D.vertex t = O.vertex t) ∧ ∀ f, D.element (O.side (f, false)) = O.deck f) ↔
        Set.InjOn L.verts {u | L.IsTet S u} := by
  constructor
  · rintro ⟨D, -, hD, -⟩ u hu u' hu' huu'
    obtain ⟨p, rfl, -⟩ := O.existsUnique_moveNode u hu
    obtain ⟨q, rfl, -⟩ := O.existsUnique_moveNode u' hu'
    have h (p : G × O.Tet) : Set.range (fun a => p.1 • D.vertex p.2 a) =
        L.verts (moveNode p.1 (O.node p.2)) := by
      rw [hD]
      exact range_smul_vertex hE O p.1 p.2
    rw [(D.existsUnique_range_eq _ (D.range_mem p.1 p.2)).unique (y₁ := p) (y₂ := q) rfl
      ((h q).trans ((congrArg _ huu'.symm).trans (h p).symm))]
  · intro h
    refine ⟨{
      toTetrahedralGluing := pairedGluing (glued O)
      vertex := fun t => ⟨O.vertex t, (O.isNumbering t).injective hL (O.isTet t)⟩
      range_mem := fun g t => ⟨_, (hE.isTet (O.isTet t) g).1, (range_smul_vertex hE O g t).symm⟩
      existsUnique_range_eq := ?_
      element := sideElement O
      element_partner := ?_
      element_smul := ?_
      element_smul_ne := ?_
      sign_vertexMap := ?_ }, rfl, fun _ => rfl, sideElement_first O⟩
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨p, rfl, hq⟩ := O.existsUnique_moveNode u hu
      exact ⟨p, range_smul_vertex hE O _ _, fun q h' => hq q <|
        h (hE.isTet (O.isTet _) _).1 hu <| Finset.coe_injective <|
          (range_smul_vertex hE O _ _).symm.trans h'⟩
    · intro s
      obtain ⟨f, rfl | rfl⟩ := exists_side O s
      · rw [partner_first, sideElement_first, sideElement_second]
      · rw [partner_second, sideElement_first, sideElement_second, inv_inv]
    · intro s c hc
      obtain ⟨f, rfl | rfl⟩ := exists_side O s
      · rw [partner_first, vertexMap_first, sideElement_first]
        exact O.vertex_glue f c hc
      · rw [partner_second, vertexMap_second, sideElement_second, inv_smul_eq_iff]
        obtain ⟨c, rfl⟩ := (O.perm f).surjective c
        rw [Equiv.symm_apply_apply]
        exact (O.vertex_glue f c fun h => hc ((congrArg _ h).trans (O.perm_apex f))).symm
    · intro s
      obtain ⟨f, rfl | rfl⟩ := exists_side O s
      · rw [partner_first, sideElement_first]
        exact deck_smul_ne hE hL h O f
      · rw [partner_second, sideElement_second, Ne, inv_smul_eq_iff]
        exact (deck_smul_ne hE hL h O f).symm
    · intro s
      obtain ⟨f, rfl | rfl⟩ := exists_side O s
      · rw [vertexMap_first, O.sign_perm]
      · rw [vertexMap_second, Equiv.Perm.sign_symm, O.sign_perm]

end Published3.Links.OrbitGluing
