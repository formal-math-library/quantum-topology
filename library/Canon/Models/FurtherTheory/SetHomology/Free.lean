import Canon.Lemmas.InfinityCat.CoherentTriangle
import Canon.Models.FurtherTheory.SetHomology.Labelled

/-!
# The free functor of framed manifolds on an algebra in sets

The elements given by labelled cubes form a symmetric monoidal functor of framed manifolds, to which
the algebra has a universal map.

## Main definitions and results

* `FurtherTheory.SetHomology.free`: this functor.
-/

open CategoryTheory SSet Simplicial Opposite
open InfinityCat FactorizationHomology ChainFactorization.TruthValueTheories

noncomputable section

namespace FurtherTheory.SetHomology

variable {n : ℕ} {A : Family (cubeFamilies.proj.{1} n)} {y y' : (FrOp.{1} n) _⦋0⦌}

theorem exists_eq_vertex (y : (FrOp.{1} n) _⦋0⦌) : ∃ Y : FrFam.{1} n, y = FrOp.vertex Y :=
  ⟨_, (FrOp.vertex_family y).symm⟩

/-- Labelled cubes move along edges. -/
theorem Labelled.exists_push (d : Labelled A y) (u : Edge y y') : ∃ d' : Labelled A y',
    ∀ j, d'.value j = fun P => P.target.act u j fun i _ => d.value i P := by
  obtain ⟨Y, rfl⟩ := exists_eq_vertex y
  obtain ⟨Y', rfl⟩ := exists_eq_vertex y'
  obtain ⟨N, e, a⟩ := d
  obtain ⟨g, rfl⟩ := exists_eq_pieceEdge e
  obtain ⟨f, rfl⟩ := exists_eq_pieceEdge u
  exact ⟨⟨N, pieceEdge (g ≫ f), a⟩, fun j => funext fun P => P.target.act_comp_apply g f _ j⟩

instance : Small.{0} (Labelled A y) := by
  obtain ⟨Y, rfl⟩ := exists_eq_vertex y
  refine small_of_surjective (α := Σ N : ℕ, ((ones n N).1 ⟶ Y) ×
    ∀ w, A.mem (cubesVertex fun _ : Fin N => 1) w) (f := fun d => ⟨d.1, pieceEdge d.2.1, d.2.2⟩) ?_
  rintro ⟨N, e, a⟩
  obtain ⟨g, rfl⟩ := exists_eq_pieceEdge e
  exact ⟨⟨N, g, a⟩, rfl⟩

instance : Nonempty (Labelled A y) := by
  obtain ⟨Y, rfl⟩ := exists_eq_vertex y
  exact ⟨⟨0, pieceEdge ⟨fun w => w.elim0, fun w => w.elim0⟩, fun w => w.elim0⟩⟩

/-- The elements of the products of the values of all functors that are given by labelled cubes. -/
abbrev Elements (A : Family (cubeFamilies.proj.{1} n)) (y : (FrOp.{1} n) _⦋0⦌)
    (i : Fin (size (FrOp.proj n) y)) : Type 1 :=
  Set.range fun d : Labelled A y => d.value i

/-- Elements over some members are given by one family of labelled cubes. -/
theorem exists_value_eq (hA : A.IsStrong) (s : Fin (size (FrOp.proj n) y) → Prop)
    (z : ∀ i, s i → Elements A y i) : ∃ d : Labelled A y, ∀ i h, d.value i = (z i h).1 := by
  classical
  have key : ∀ i, ∃ d : Labelled A y, ∀ h, d.value i = (z i h).1 := fun i => by
    by_cases h : s i
    · exact (z i h).2.imp fun d hd _ => hd
    · exact ⟨Classical.arbitrary _, fun h' => (h h').elim⟩
  choose d hd using key
  obtain ⟨Y, rfl⟩ := exists_eq_vertex y
  obtain ⟨D, hD⟩ := exists_merge hA Y d
  exact ⟨D, fun i h => (hD i).trans (hd i h)⟩

/-- The action of an edge on elements given by labelled cubes. -/
def Elements.act (hA : A.IsStrong) (u : Edge y y') (j : Fin (size (FrOp.proj n) y'))
    (z : ∀ i, idx (FrOp.proj n) u i = some j → Elements A y i) : Elements A y' j :=
  ⟨fun P => P.target.act u j fun i hi => (z i hi).1 P, by
    obtain ⟨d, hd⟩ := exists_value_eq hA _ z
    obtain ⟨d', hd'⟩ := d.exists_push u
    refine ⟨d', (hd' j).trans (funext fun P => ?_)⟩
    exact congrArg (P.target.act u j) (funext₂ fun i hi => congrFun (hd i hi) P)⟩

/-- The functor of the elements given by labelled cubes. -/
def free (hA : A.IsStrong) : Family (FrOp.proj.{1} n) where
  mem y i := Shrink.{0} (Elements A y i)
  act u j z := equivShrink _ (Elements.act hA u j fun i hi => (equivShrink _).symm (z i hi))
  act_id y j z := by
    refine (equivShrink _).symm.injective (Subtype.ext (funext fun P => ?_))
    rw [Equiv.symm_apply_apply]
    exact P.target.act_id y j _
  act_comp s k z := by
    refine congrArg _ (Subtype.ext (funext fun P => ?_))
    simp only [Equiv.symm_apply_apply]
    exact P.target.act_comp s k _

/-- The value of an element in a functor. -/
def Probe.read (P : Probe A) {i : Fin (size (FrOp.proj n) y)} (v : Shrink.{0} (Elements A y i)) :
    P.target.mem y i :=
  ((equivShrink (Elements A y i)).symm v).1 P

theorem Probe.read_equivShrink (P : Probe A) {i : Fin (size (FrOp.proj n) y)} (e : Elements A y i) :
    P.read (equivShrink _ e) = e.1 P :=
  congrFun (congrArg Subtype.val (Equiv.symm_apply_apply (equivShrink (Elements A y i)) e)) P

theorem exists_eq_cubesVertex (x : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌) :
    ∃ (m : ℕ) (k : Fin m → ℕ), x = cubesVertex k := by
  obtain ⟨v, hv⟩ := x
  obtain ⟨⟨⟨m⟩, P⟩, rfl⟩ := exists_eq_vertex v
  obtain ⟨k, rfl⟩ : ∃ k : Fin m → ℕ, P = fun i => Sum.inl (k i) := by
    choose k hk using (vertex_mem_cubeFamilies_iff _).1 hv
    exact ⟨k, funext hk⟩
  exact ⟨m, k, rfl⟩

/-- An element of an algebra is given by labelled cubes. -/
theorem mem_elements (hA : A.IsStrong) {x : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌}
    (i : Fin (size (cubeFamilies.proj n) x)) (z : A.mem x i) :
    (fun P : Probe A => P.hom.app x i z) ∈ Set.range fun d : Labelled A x.1 => d.value i := by
  classical
  obtain ⟨m, k, rfl⟩ := exists_eq_cubesVertex x
  let f : ones n 0 ⟶ RectFam.cubes k := ⟨⟨fun w => w.elim0, fun w => w.elim0⟩, fun w => w.elim0⟩
  let z₀ : ∀ i, A.mem (cubesVertex k) i := fun i => A.act (cubeEdge f) i fun w _ => w.elim0
  obtain ⟨d, hd⟩ := exists_split hA k (Function.update z₀ i z)
  refine ⟨d, (hd i).trans (funext fun P => ?_)⟩
  rw [Function.update_self]

/-- The universal map. -/
def freeUnit (hA : A.IsStrong) : A.Hom ((free hA).restrict (cubeFamilies.{1} n).ι) where
  app x i z := equivShrink _ ⟨fun P => P.hom.app x i z, mem_elements hA i z⟩
  naturality u j z := by
    refine congrArg _ (Subtype.ext (funext fun P => (P.hom.naturality u j z).trans ?_))
    refine congrArg (P.target.act (u.map (cubeFamilies n).ι) j) (funext₂ fun i hi => ?_)
    simp only [Equiv.symm_apply_apply]

theorem read_freeUnit (hA : A.IsStrong) {x : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌}
    (i : Fin (size (cubeFamilies.proj n) x)) (z : A.mem x i) (P : Probe A) :
    P.read ((freeUnit hA).app x i z) = P.hom.app x i z :=
  P.read_equivShrink (y := x.1) ⟨fun P => P.hom.app x i z, mem_elements hA i z⟩

/-- The element of labelled cubes is the action of their embedding on the labels. -/
theorem equivShrink_value (hA : A.IsStrong) (d : Labelled A y) (i : Fin (size (FrOp.proj n) y)) :
    equivShrink (Elements A y i) ⟨d.value i, d, rfl⟩ = (free hA).act d.edge i fun w _ =>
      (freeUnit hA).app (cubesVertex fun _ : Fin d.number => 1) w (d.label w) := by
  refine congrArg _ (Subtype.ext (funext fun P => ?_))
  exact congrArg (P.target.act d.edge i) (funext₂ fun w _ =>
    (read_freeUnit hA (x := cubesVertex fun _ : Fin d.number => 1) w (d.label w) P).symm)

/-- **The unit is universal.** -/
theorem existsUnique_hom (hA : A.IsStrong) {T : Family (FrOp.proj.{1} n)} (hT : T.IsStrong)
    (φ : A.Hom (T.restrict (cubeFamilies.{1} n).ι)) : ∃! ψ : (free hA).Hom T, ∀ x i z,
      ψ.app ((cubeFamilies.{1} n).ι.app _ x) i ((freeUnit hA).app x i z) = φ.app x i z := by
  let P : Probe A := ⟨T, hT, φ⟩
  refine ⟨⟨fun y i v => P.read v, fun u j z => P.read_equivShrink _⟩,
    fun x i z => read_freeUnit hA i z P, fun ψ hψ => ?_⟩
  refine Family.Hom.ext (funext₂ fun y i => funext fun v => ?_)
  obtain ⟨⟨_, d, rfl⟩, rfl⟩ := (equivShrink (Elements A y i)).surjective v
  refine Eq.trans ?_ (P.read_equivShrink _).symm
  refine (congrArg (ψ.app y i) (equivShrink_value hA d i)).trans
    ((ψ.naturality d.edge i _).trans ?_)
  exact congrArg (T.act d.edge i) (funext₂ fun w _ =>
    hψ (cubesVertex fun _ : Fin d.number => 1) w (d.label w))

/-- The triangle of a homotopy from a morphism to a composite. -/
def homotopyTriangle {X Y Z : FrFam.{1} n} (f : X ⟶ Y) (g : Y ⟶ Z) {w : X ⟶ Z}
    (γ : (SimplicialCategory.sHom X Z) _⦋1⦌)
    (h₁ : (SimplicialCategory.sHom X Z).δ 1 γ = SimplicialCategory.homEquiv' X Z w)
    (h₀ : (SimplicialCategory.sHom X Z).δ 0 γ = SimplicialCategory.homEquiv' X Z (f ≫ g)) :
    Edge.CompStruct (pieceEdge f) (pieceEdge g) (pieceEdge w) :=
  Edge.CompStruct.mk (X := FrOp n) (CoherentNerve.triangle f g γ h₀)
    (CoherentNerve.δ_two_triangle f g γ h₀) (CoherentNerve.δ_zero_triangle f g γ h₀)
    ((CoherentNerve.δ_one_triangle f g γ h₀).trans (by
      rw [h₁, Equiv.symm_apply_apply]
      rfl))

/-- Labelled cubes move back along coCartesian edges. -/
theorem Labelled.exists_pull (d' : Labelled A y') (u : Edge y y')
    (hu : IsCoCartesianEdge (FrOp.proj n) u.edge) : ∃ d : Labelled A y,
    ∀ j, d'.value j = fun P => P.target.act u j fun i _ => d.value i P := by
  obtain ⟨Y, rfl⟩ := exists_eq_vertex y
  obtain ⟨Y', rfl⟩ := exists_eq_vertex y'
  obtain ⟨N, e, a⟩ := d'
  obtain ⟨h', rfl⟩ := exists_eq_pieceEdge e
  obtain ⟨f, rfl⟩ := exists_eq_pieceEdge u
  obtain ⟨X', e, g, g', -, γ, he, rfl, -, -, hγ₁, hγ₀⟩ :=
    FrOp.exists_isExact_comp_of_isCoCartesianEdge f hu
  obtain ⟨h, hh⟩ := exists_comp_eq he (fun _ => rfl) (h' ≫ g')
  refine ⟨⟨N, pieceEdge h, a⟩, fun j => funext fun P => ?_⟩
  let T := P.target
  let l := fun w => P.hom.app (cubesVertex fun _ : Fin N => 1) w (a w)
  let z := fun k => T.act (pieceEdge h') k fun w _ => l w
  symm
  calc T.act (pieceEdge (e ≫ g)) j (fun i _ => T.act (pieceEdge h) i fun w _ => l w)
    _ = T.act (pieceEdge (h ≫ e ≫ g)) j fun w _ => l w := (T.act_comp_apply _ _ l j).symm
    _ = T.act (pieceEdge (h' ≫ g' ≫ g)) j fun w _ => l w := by
      rw [← Category.assoc, hh, Category.assoc]
    _ = T.act (pieceEdge (g' ≫ g)) j fun k _ => z k := T.act_comp_apply _ _ l j
    _ = T.act (pieceEdge g) j fun i _ => T.act (pieceEdge g') i fun k _ => z k :=
      T.act_comp_apply _ _ z j
    _ = T.act (pieceEdge (𝟙 _)) j fun k _ => z k :=
      (T.act_comp (homotopyTriangle g' g γ hγ₁ hγ₀) j fun k _ => z k).symm
    _ = z j := (Family.act_congr (pieceEdge_id _) j _).trans (T.act_id _ j _)

theorem isStrong_free (hA : A.IsStrong) : (free hA).IsStrong := by
  have key : ∀ {y y' : (FrOp.{1} n) _⦋0⦌} (u : Edge y y') (j) (z : ∀ i, _ → (free hA).mem y i)
      (P : Probe A), P.read ((free hA).act u j z) = P.target.act u j fun i hi => P.read (z i hi) :=
    fun u j z P => P.read_equivShrink _
  refine fun {y y'} u hu j => ⟨fun z z' h => funext₂ fun i hi => ?_, fun v => ?_⟩
  · refine (equivShrink (Elements A y i)).symm.injective (Subtype.ext (funext fun P => ?_))
    have h' := (key u j z P).symm.trans ((congrArg P.read h).trans (key u j z' P))
    exact congrFun₂ ((P.isStrong u hu j).1 h') i hi
  · obtain ⟨⟨_, d', rfl⟩, rfl⟩ := (equivShrink (Elements A y' j)).surjective v
    obtain ⟨d, hd⟩ := d'.exists_pull u hu
    refine ⟨fun i _ => equivShrink (Elements A y i) ⟨d.value i, d, rfl⟩, ?_⟩
    refine congrArg _ (Subtype.ext (funext fun P => Eq.trans ?_ (congrFun (hd j) P).symm))
    exact congrArg (P.target.act u j) (funext₂ fun i _ => P.read_equivShrink ⟨d.value i, d, rfl⟩)

end FurtherTheory.SetHomology
