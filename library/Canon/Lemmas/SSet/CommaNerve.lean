import Canon.AlgebraicTopology.HomotopyColimit.Cofinality
import Canon.AlgebraicTopology.Quasicategory.Comma
import Canon.Lemmas.Quasicategory.NerveLimit
import Canon.Lemmas.SSet.CoconeSpaceNerve
import Canon.Lemmas.SSet.HomSpaceNerveWeak

/-!
# Comma objects over the nerve of a preorder

The comma object `p ↓ q` of two maps `p : E ⟶ B` and `q : F ⟶ B` of simplicial sets lies over
`E × F`.  Over the nerve `N(P)` of a preorder it is the part of `E × F` on which `p ≤ q`: a
vertex of it has its two components in order, every vertex of `E × F` in order comes from it,
and it is all of `E × F` when `p ≤ q` throughout.

The file also holds the facts on simplicial sets without vertices that the comparison of such
comma objects needs: a map between two of them is an isomorphism, an isomorphism is a weak
equivalence, and a weak equivalence out of one of them has a target without vertices.

## Main results

* `SSet.isWeakEquivalence_of_isIso`, `SSet.isWeakEquivalence_of_isEmpty_vertices`,
  `SSet.isEmpty_vertices_of_isWeakEquivalence`: weak equivalences and simplicial sets without
  vertices.
* `SSet.CommaNerve.ev_toArrow_zero`, `SSet.CommaNerve.ev_toArrow_one`: the ends of the arrow of
  a vertex of a comma object.
* `SSet.CommaNerve.le_of_comma_vertex`, `SSet.CommaNerve.exists_comma_vertex`,
  `SSet.CommaNerve.isIso_toProd`: the comma object over the nerve of a preorder.
* `SSet.CommaNerve.legs_app_zero`, `SSet.CommaNerve.legs_app_one`,
  `SSet.CommaNerve.legs_app_le_coconeApex`: the values of the map `Δ[1] × K ⟶ X` of the legs of a
  cocone.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

section VertexFree

/-- A simplicial set without vertices has no simplices. -/
theorem isEmpty_obj_of_isEmpty_vertices {X : SSet.{u}} (h : IsEmpty (X _⦋0⦌))
    (n : SimplexCategoryᵒᵖ) : IsEmpty (X.obj n) :=
  ⟨fun x => h.elim (X.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)⟩

/-- The map out of a simplicial set without vertices. -/
def fromOfIsEmptyVertices {X : SSet.{u}} (h : IsEmpty (X _⦋0⦌)) (Y : SSet.{u}) : X ⟶ Y where
  app n := ↾fun x => (isEmpty_obj_of_isEmpty_vertices h n).elim x
  naturality _ _ _ := by
    ext x
    exact (isEmpty_obj_of_isEmpty_vertices h _).elim x

/-- Two maps out of a simplicial set without vertices are equal. -/
theorem hom_ext_of_isEmpty_vertices {X Y : SSet.{u}} (h : IsEmpty (X _⦋0⦌)) (f g : X ⟶ Y) :
    f = g := by
  ext n x
  exact (isEmpty_obj_of_isEmpty_vertices h n).elim x

/-- A map between simplicial sets without vertices is an isomorphism. -/
theorem isIso_of_isEmpty_vertices {X Y : SSet.{u}} (hX : IsEmpty (X _⦋0⦌))
    (hY : IsEmpty (Y _⦋0⦌)) (f : X ⟶ Y) : IsIso f :=
  ⟨⟨fromOfIsEmptyVertices hY X, hom_ext_of_isEmpty_vertices hX _ _,
    hom_ext_of_isEmpty_vertices hY _ _⟩⟩

/-- A simplicial set without vertices is a Kan complex: a horn has a vertex. -/
theorem kanComplex_of_isEmpty_vertices {X : SSet.{u}} (h : IsEmpty (X _⦋0⦌)) : KanComplex X :=
  KanComplex.iff.2 fun n i f _ => isEmptyElim
    ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app _ (stdSimplex.const n 0 (Opposite.op ⦋0⦌)))

end VertexFree

section WeakEquivalence

/-- An isomorphism of simplicial sets is a weak equivalence. -/
theorem isWeakEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · rw [IsIso.hom_inv_id_assoc]
    exact .refl _
  · have e := eqvGen_homotopy_precomp (inv f) hh
    rwa [IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc] at e

/-- A map between simplicial sets without vertices is a weak equivalence. -/
theorem isWeakEquivalence_of_isEmpty_vertices {X Y : SSet.{u}} (hX : IsEmpty (X _⦋0⦌))
    (hY : IsEmpty (Y _⦋0⦌)) (f : X ⟶ Y) : IsWeakEquivalence f :=
  have := isIso_of_isEmpty_vertices hX hY f
  isWeakEquivalence_of_isIso f

/-- The target of a weak equivalence out of a simplicial set without vertices has no vertices:
the source is a Kan complex, and it receives a map from the target. -/
theorem isEmpty_vertices_of_isWeakEquivalence {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : IsWeakEquivalence f) (hX : IsEmpty (X _⦋0⦌)) : IsEmpty (Y _⦋0⦌) := by
  have := kanComplex_of_isEmpty_vertices hX
  obtain ⟨k, -⟩ := (hf X).1 (𝟙 X)
  exact ⟨fun y => hX.elim (k.app _ y)⟩

end WeakEquivalence

namespace CommaNerve

open InitialVertex NerveLimit

section Separated

variable {X : SSet.{u}}

/-- An arrow of a simplicial set separated by vertices is determined by its two ends. -/
theorem mono_lift_evVertex (hX : VertexSeparated X) :
    Mono (lift (X.evVertex 0) (X.evVertex 1)) := by
  refine ⟨fun {T} φ ψ h => ?_⟩
  have h0 : φ ≫ X.evVertex 0 = ψ ≫ X.evVertex 0 := by
    simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) h
  have h1 : φ ≫ X.evVertex 1 = ψ ≫ X.evVertex 1 := by
    simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) h
  apply uncurry_injective
  refine hX _ _ ?_
  rintro ⟨a, t⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  have h' : φ ≫ X.evVertex i = ψ ≫ X.evVertex i := by
    fin_cases i
    · exact h0
    · exact h1
  have key : ∀ χ : T ⟶ (ihom Δ[1]).obj X, (uncurry χ).app (op ⦋0⦌) (V i, t) =
      ((ihom.ev Δ[0]).app X).app _
        ((stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌), (χ ≫ X.evVertex i).app _ t) := by
    intro χ
    rw [uncurry_eq]
    exact (ev_evVertex X i _ _).symm
  exact (key φ).trans ((congrArg (fun χ' : T ⟶ (ihom Δ[0]).obj X =>
    ((ihom.ev Δ[0]).app X).app _
      ((stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌), χ'.app (op ⦋0⦌) t)) h').trans
    (key ψ).symm)

end Separated

section Ends

variable {B E F : SSet.{u}} (p : E ⟶ B) (q : F ⟶ B)

/-- The arrow of a vertex of the comma object `p ↓ q` starts at the image under `p` of its first
component. -/
theorem ev_toArrow_zero (w : (comma p q) _⦋0⦌) :
    ((ihom.ev Δ[1]).app B).app _ (V 0, (comma.toArrow p q).app _ w) =
      p.app _ ((comma.toProd p q).app _ w).1 := by
  have h := congrArg (fun χ : comma p q ⟶ (ihom Δ[0]).obj B => χ.app (op ⦋0⦌) w)
    ((pullback.condition (f := lift (B.evVertex 0) (B.evVertex 1))
      (g := (p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q ≫ B.toEHomStdSimplexZero))) =≫ fst _ _)
  simp only [Category.assoc, lift_fst, tensorHom_fst] at h
  exact (ev_evVertex B 0 (stdSimplex.obj₀Equiv.symm 0) _).symm.trans
    ((congrArg (fun z => ((ihom.ev Δ[0]).app B).app (op ⦋0⦌)
      ((stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌), z)) h).trans (ev_toEHom B _ _))

/-- The arrow of a vertex of the comma object `p ↓ q` ends at the image under `q` of its second
component. -/
theorem ev_toArrow_one (w : (comma p q) _⦋0⦌) :
    ((ihom.ev Δ[1]).app B).app _ (V 1, (comma.toArrow p q).app _ w) =
      q.app _ ((comma.toProd p q).app _ w).2 := by
  have h := congrArg (fun χ : comma p q ⟶ (ihom Δ[0]).obj B => χ.app (op ⦋0⦌) w)
    ((pullback.condition (f := lift (B.evVertex 0) (B.evVertex 1))
      (g := (p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q ≫ B.toEHomStdSimplexZero))) =≫ snd _ _)
  simp only [Category.assoc, lift_snd, tensorHom_snd] at h
  exact (ev_evVertex B 1 (stdSimplex.obj₀Equiv.symm 0) _).symm.trans
    ((congrArg (fun z => ((ihom.ev Δ[0]).app B).app (op ⦋0⦌)
      ((stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌), z)) h).trans (ev_toEHom B _ _))

end Ends

section Nerve

variable {P : Type u} [Preorder P] {E F : SSet.{u}} (p : E ⟶ nerve P) (q : F ⟶ nerve P)

/-- The two components of a vertex of the comma object `p ↓ q` over the nerve of a preorder are
in order. -/
theorem le_of_comma_vertex (w : (comma p q) _⦋0⦌) :
    nerveEquiv (p.app _ ((comma.toProd p q).app _ w).1) ≤
      nerveEquiv (q.app _ ((comma.toProd p q).app _ w).2) := by
  have h := arrow_le ((comma.toArrow p q).app _ w)
  rwa [ev_toArrow_zero, ev_toArrow_one] at h

section Lift

variable {T : SSet.{u}} (b : T ⟶ E ⊗ F)
  (hle : ∀ t : T _⦋0⦌, nerveEquiv ((b ≫ fst E F ≫ p).app _ t) ≤
    nerveEquiv ((b ≫ snd E F ≫ q).app _ t))

/-- The end at the vertex `i` of the curried homotopy between two maps into the nerve of a
preorder that are in order. -/
theorem curry_switch_comp_evVertex {Z : SSet.{u}} (f g : Z ⟶ nerve P)
    (h : ∀ z : Z _⦋0⦌, nerveEquiv (f.app _ z) ≤ nerveEquiv (g.app _ z)) :
    curry (switch f g h) ≫ (nerve P).evVertex 0 = f ≫ (nerve P).toEHomStdSimplexZero ∧
      curry (switch f g h) ≫ (nerve P).evVertex 1 = g ≫ (nerve P).toEHomStdSimplexZero := by
  rw [comp_toEHomStdSimplexZero, comp_toEHomStdSimplexZero]
  constructor
  · refine (curry_comp_eHomWhiskerRight _ _).trans (congrArg curry ?_)
    refine nerve_hom_ext_of_vertices ?_
    rintro ⟨a, z⟩
    exact (congrArg (fun t => (switch f g h).app (op ⦋0⦌) (t, z)) (const_app_zero _ a)).trans
      (switch_zero f g h z)
  · refine (curry_comp_eHomWhiskerRight _ _).trans (congrArg curry ?_)
    refine nerve_hom_ext_of_vertices ?_
    rintro ⟨a, z⟩
    exact (congrArg (fun t => (switch f g h).app (op ⦋0⦌) (t, z)) (const_app_zero _ a)).trans
      (switch_one f g h z)

/-- A map to `E × F` whose two components are in order under `p` and `q` lifts to the comma
object `p ↓ q` over the nerve of a preorder. -/
noncomputable def commaLift : T ⟶ comma p q :=
  pullback.lift (curry (switch (b ≫ fst E F ≫ p) (b ≫ snd E F ≫ q) hle)) b (by
    obtain ⟨h0, h1⟩ := curry_switch_comp_evVertex (b ≫ fst E F ≫ p) (b ≫ snd E F ≫ q) hle
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst]
      exact h0.trans (by simp only [Category.assoc])
    · simp only [Category.assoc, tensorHom_snd]
      exact h1.trans (by simp only [Category.assoc]))

theorem commaLift_toProd : commaLift p q b hle ≫ comma.toProd p q = b :=
  pullback.lift_snd _ _ _

end Lift

/-- When every vertex of `E` lies under every vertex of `F`, after `p` and `q`, the comma object
`p ↓ q` over the nerve of a preorder is the whole product `E × F`. -/
theorem isIso_toProd (hle : ∀ z : (E ⊗ F : SSet.{u}) _⦋0⦌,
    nerveEquiv (p.app _ z.1) ≤ nerveEquiv (q.app _ z.2)) : IsIso (comma.toProd p q) := by
  have := mono_lift_evVertex (vertexSeparated_nerve P)
  have hs : commaLift p q (𝟙 _) hle ≫ comma.toProd p q = 𝟙 _ := commaLift_toProd p q (𝟙 _) hle
  have c : comma.toArrow p q ≫ lift ((nerve P).evVertex 0) ((nerve P).evVertex 1) =
      comma.toProd p q ≫ ((p ≫ (nerve P).toEHomStdSimplexZero) ⊗ₘ
        (q ≫ (nerve P).toEHomStdSimplexZero)) := pullback.condition
  have h2 : (comma.toProd p q ≫ commaLift p q (𝟙 _) hle) ≫ comma.toProd p q =
      𝟙 _ ≫ comma.toProd p q := by
    rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
  have h1 : (comma.toProd p q ≫ commaLift p q (𝟙 _) hle) ≫ comma.toArrow p q =
      𝟙 _ ≫ comma.toArrow p q := by
    rw [← cancel_mono (lift ((nerve P).evVertex 0) ((nerve P).evVertex 1))]
    calc ((comma.toProd p q ≫ commaLift p q (𝟙 _) hle) ≫ comma.toArrow p q) ≫
          lift ((nerve P).evVertex 0) ((nerve P).evVertex 1)
        = ((comma.toProd p q ≫ commaLift p q (𝟙 _) hle) ≫ comma.toProd p q) ≫
            ((p ≫ (nerve P).toEHomStdSimplexZero) ⊗ₘ (q ≫ (nerve P).toEHomStdSimplexZero)) := by
          rw [Category.assoc, c, ← Category.assoc]
      _ = (𝟙 _ ≫ comma.toArrow p q) ≫ lift ((nerve P).evVertex 0) ((nerve P).evVertex 1) := by
          rw [h2, Category.id_comp, Category.id_comp, c]
  exact ⟨⟨commaLift p q (𝟙 _) hle, pullback.hom_ext h1 h2, hs⟩⟩

/-- Every vertex of `E × F` whose components are in order under `p` and `q` comes from a vertex
of the comma object `p ↓ q` over the nerve of a preorder. -/
theorem exists_comma_vertex (z : (E ⊗ F : SSet.{u}) _⦋0⦌)
    (hz : nerveEquiv (p.app _ z.1) ≤ nerveEquiv (q.app _ z.2)) :
    ∃ w : (comma p q) _⦋0⦌, (comma.toProd p q).app _ w = z := by
  have hle : ∀ t : (Δ[0] : SSet.{u}) _⦋0⦌,
      nerveEquiv (((const z : (Δ[0] : SSet.{u}) ⟶ E ⊗ F) ≫ fst E F ≫ p).app _ t) ≤
        nerveEquiv (((const z : (Δ[0] : SSet.{u}) ⟶ E ⊗ F) ≫ snd E F ≫ q).app _ t) := by
    intro t
    have e : (const z : (Δ[0] : SSet.{u}) ⟶ E ⊗ F).app _ t = z := const_app_zero z t
    change nerveEquiv (p.app _ ((const z : (Δ[0] : SSet.{u}) ⟶ E ⊗ F).app _ t).1) ≤
      nerveEquiv (q.app _ ((const z : (Δ[0] : SSet.{u}) ⟶ E ⊗ F).app _ t).2)
    rw [e]
    exact hz
  refine ⟨(commaLift p q (const z) hle).app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
  exact (congrArg (fun χ : (Δ[0] : SSet.{u}) ⟶ E ⊗ F => χ.app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 0)) (commaLift_toProd p q (const z) hle)).trans
      (const_app_zero z _)

end Nerve

section Legs

/-- The map `Δ[1] × K ⟶ X` of the legs of a cocone starts at the diagram. -/
theorem legs_app_zero {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) (k : K _⦋0⦌) :
    ((Δ[1] ◁ (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
        uncurry (yonedaEquiv.symm (coconeLegs c)) : K ⟶ (ihom Δ[1]).obj X)) ≫
      (ihom.ev Δ[1]).app X).app _ (V 0, k) = p.app _ k :=
  (legs_app (coconeLegs c) (V 0) k).trans (ChainColimit.ev₂_legs_zero p c k)

/-- The map `Δ[1] × K ⟶ X` of the legs of a cocone ends at the apex. -/
theorem legs_app_one {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) (k : K _⦋0⦌) :
    ((Δ[1] ◁ (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
        uncurry (yonedaEquiv.symm (coconeLegs c)) : K ⟶ (ihom Δ[1]).obj X)) ≫
      (ihom.ev Δ[1]).app X).app _ (V 1, k) = coconeApex c :=
  (legs_app (coconeLegs c) (V 1) k).trans (ChainColimit.ev₂_legs_one p c k)

/-- In the nerve of a preorder, the values of the map `Δ[1] × K ⟶ N(P)` of the legs of a cocone
lie under the apex. -/
theorem legs_app_le_coconeApex {P : Type u} [Preorder P] {K : SSet.{u}} {p : K ⟶ nerve P}
    (c : (coconeSpace p) _⦋0⦌) (z : (Δ[1] ⊗ K : SSet.{u}) _⦋0⦌) :
    nerveEquiv (((Δ[1] ◁ (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
        uncurry (yonedaEquiv.symm (coconeLegs c)) : K ⟶ (ihom Δ[1]).obj (nerve P))) ≫
      (ihom.ev Δ[1]).app (nerve P)).app _ z) ≤ nerveEquiv (coconeApex c) := by
  obtain ⟨t, k⟩ := z
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases i
  · exact (congrArg nerveEquiv (legs_app_zero c k)).trans_le (nerve_app_le_coconeApex p c k)
  · exact (congrArg nerveEquiv (legs_app_one c k)).le

end Legs

end CommaNerve

end SSet
