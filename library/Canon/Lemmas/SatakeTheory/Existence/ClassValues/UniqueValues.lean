import Canon.Lemmas.LanglandsTheory.UnitAssociative.UnaryClasses
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.TestMaps
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ValueComposites

/-!
# Values of operators exist and are unique

Where the level and the algebra stay the same, the values of a section along maps of test points are
bijections on classes.  So classes at the inputs of an operation have one value at its output.

## Main results

* `SatakeTheory.existsUnique_isValue`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Koszul
  LanglandsTheory LanglandsSpectral

namespace SatakeTheory

/-- Classes with degrees at a quasi-isomorphism. -/
theorem bijective_degreeClass {k : Type u} [CommRing k] {A B : ModuleTuple.{u} k} (F : A ⟶ B)
    {i : Fin A.index.card} {j : Fin B.index.card} (hi : fibre F.indexHom j = {i})
    (h : (F.maps j).IsQuasiIsoAt i) :
    Function.Bijective fun ξ : DegreeClass (A.obj i) =>
      (⟨ξ.1, unaryClass F j hi _ ξ.2⟩ : DegreeClass (B.obj j)) := by
  refine ⟨fun ξ ξ' e => ?_, fun η => ?_⟩
  · obtain ⟨n, x⟩ := ξ
    obtain ⟨n', x'⟩ := ξ'
    obtain rfl : n = n' := congrArg Sigma.fst e
    exact congrArg (Sigma.mk n) ((bijective_unaryClass_of_isQuasiIsoAt F hi h n).1
      (eq_of_heq (Sigma.mk.inj e).2))
  · obtain ⟨n, y⟩ := η
    obtain ⟨x, rfl⟩ := (bijective_unaryClass_of_isQuasiIsoAt F hi h n).2 y
    exact ⟨⟨n, x⟩, rfl⟩

/-- The degrees of values. -/
theorem Takes.degree {k : Type u} [CommRing k] {a b : (moduleFamily k) _⦋0⦌} {f : SSet.Edge a b}
    {x : ∀ i, VertexClass a i} {η : ClassTuple k} (h : Takes f ⟨a, x⟩ η) {m : ℤ}
    (hm : ∀ j, ∑ c ∈ fibre (levelEdgeMap f).indexHom j, (x c).1 = m) (q) : (η.cls q).1 = m := by
  obtain ⟨_, h₁, rfl⟩ := h
  cases h₁
  exact hm q

/-- Signs of the classes at the positions come out of the values. -/
theorem Takes.signs {k : Type u} [CommRing k] {a b : (moduleFamily k) _⦋0⦌} {f : SSet.Edge a b}
    {x : ∀ i, VertexClass a i} {η : ClassTuple k} (h : Takes f ⟨a, x⟩ η)
    (e : Fin (vertexTuple a).index.card → ℤ) {m : ℤ}
    (hm : ∀ j, ∑ c ∈ fibre (levelEdgeMap f).indexHom j, e c = m) :
    Takes f ⟨a, fun i => (x i).smul (e i).negOnePow⟩ (η.smul m.negOnePow) := by
  obtain ⟨_, h₁, rfl⟩ := h
  cases h₁
  refine ⟨_, rfl, congrArg (ClassTuple.mk b) (funext fun j => ?_)⟩
  rw [degreeValue_signs, hm]

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {n : ℕ}
  {T : Type (u + 1)} [Category.{u} T] {o : T ⥤ Operation π} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {G : nerve (OperationTest o) ⟶ W}
  (hG : G ≫ ω = smallNerveMap (Comma.snd _ _)) {σ : ComposableArrows O n} {k : Type u} [CommRing k]
  [Algebra ℚ k] {s : partPoints ω σ ⟶ moduleFamily k} {β : W ⟶ DGAlgebra k}
  (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s) {R : nerve T ⟶ DGAlgebra k}
  (hR : G ≫ β = nerveMap (Comma.fst o (𝟭 _)) ≫ R)

include hs hR in
/-- Where the level, the positions and the algebra stay the same all classes come from one class. -/
theorem existsUnique_takes {c c' : PartTest o σ} {f : c ⟶ c'}
    (hl : c.right.level = c'.right.level) (hf : KeepsAlgebra R f.left)
    (hp : ∀ p, ∃ q, (levelEdgeMap (testEdge hG s f)).indexHom p = some q) {η : ClassTuple k}
    (hη : η.vertex = s.app _ (testPart hG c').point) : ∃! ξ, Takes (testEdge hG s f) ξ η := by
  obtain ⟨_, y⟩ := η
  subst hη
  have hfib {p q} (h : (levelEdgeMap (testEdge hG s f)).indexHom p = some q) :
      fibre (levelEdgeMap (testEdge hG s f)).indexHom q = {p} := by
    obtain ⟨p', hp'⟩ := exists_fibre_testEdge_eq hG hs hl q
    have hm := mem_fibre.2 h
    rw [hp'] at hm ⊢
    exact congrArg _ (Finset.mem_singleton.1 hm).symm
  have hbij {p q} (h : (levelEdgeMap (testEdge hG s f)).indexHom p = some q) :=
    bijective_degreeClass _ (hfib h) (isQuasiIsoAt_testEdge hG hs hR hl hf (hfib h))
  choose q hq using hp
  choose x hx using fun p => (hbij (hq p)).2 (y (q p))
  refine ⟨⟨_, x⟩, ⟨x, rfl, congrArg (ClassTuple.mk _) (funext fun j => ?_)⟩, ?_⟩
  · obtain ⟨p, hp'⟩ := exists_fibre_testEdge_eq hG hs hl j
    obtain rfl : q p = j := Option.some_injective _ ((hq p).symm.trans
      (mem_fibre.1 (hp' ▸ Finset.mem_singleton_self p)))
    exact (hx p).symm.trans (degreeValue_of_fibre_eq _ _ hp' x).symm
  · rintro _ ⟨x', rfl, h⟩
    refine congrArg (ClassTuple.mk _) (funext fun p => (hbij (hq p)).1 ?_)
    exact (degreeValue_of_fibre_eq _ _ (hfib (hq p)) x').symm.trans
      ((congrFun (eq_of_heq (ClassTuple.mk.inj h).2) (q p)).symm.trans (hx p).symm)
variable {i j : Fin (n + 1)} (hij : i ≤ j)

omit [Algebra ℚ k] in
/-- The position of the value at the identity of a colour. -/
theorem valuePosition_levelPart {a : Fin (π.obj (σ.obj i)).card} {z : T}
    (g : o.obj z ⟶ (SubOperation.toOperation σ).obj (levelPart σ i a)) (q) :
    valuePosition hG hs ⟨z, levelPart σ i a, g⟩ q = a :=
  Option.some_injective _ ((positionMap_le_refl _).symm.trans
    (SubOperation.mem_leaves.1 (valuePosition_mem hG hs ⟨z, levelPart σ i a, g⟩ q)))

include hs hR in
/-- **Classes at the inputs of an operation are classes at the whole of it.** -/
theorem existsUnique_inputs {b : Fin (π.obj (σ.obj j)).card} {z : T}
    {g : o.obj z ⟶ (SubOperation.toOperation σ).obj (intervalPart σ hij b)}
    {ξ : Fin (π.obj (σ.obj i)).card → ClassTuple k}
    (hξ : ∀ a (ha : positionMap π (σ.map (homOfLE hij)) a = some b), (ξ a).vertex = s.app _
      (testPart hG ⟨z, levelPart σ i a,
        g ≫ (SubOperation.toOperation σ).map (atInput hij ha)⟩).point) :
    ∃! ζ : ClassTuple k, ζ.vertex = s.app _ (testPart hG ⟨z, intervalPart σ hij b, g⟩).point ∧
      ∀ a (ha : positionMap π (σ.map (homOfLE hij)) a = some b),
        Takes (testEdge hG s (shrink (g := g) (atInput hij ha) rfl)) ζ (ξ a) := by
  classical
  let c : PartTest o σ := ⟨z, intervalPart σ hij b, g⟩
  have hp (p) : positionMap π (σ.map (homOfLE hij)) (valuePosition hG hs c p) = some b :=
    SubOperation.mem_leaves.1 (valuePosition_mem hG hs c p)
  have hq (a) (ha : positionMap π (σ.map (homOfLE hij)) a = some b) (q) :=
    valuePosition_levelPart hG hs (g ≫ (SubOperation.toOperation σ).map (atInput hij ha)) q
  have hidx (a) (ha : positionMap π (σ.map (homOfLE hij)) a = some b) (p q) :
      (levelEdgeMap (testEdge hG s (shrink (g := g) (atInput hij ha) rfl))).indexHom p = some q ↔
        valuePosition hG hs c p = a := by
    rw [indexHom_testEdge_eq_some_iff hG hs, hq a ha q]
    exact ⟨fun h => Option.some_injective _ ((positionMap_le_refl _).symm.trans h),
      fun h => (positionMap_le_refl _).trans (congrArg some h)⟩
  have hex (p) : ∃ q, (levelEdgeMap (testEdge hG s
      (shrink (g := g) (atInput hij (hp p)) rfl))).indexHom p = some q :=
    exists_indexHom_testEdge_eq hG hs (SubOperation.mem_leaves.2 (positionMap_le_refl _))
      (positionMap_le_refl _)
  have hfib (a) (ha : positionMap π (σ.map (homOfLE hij)) a = some b) (p q)
      (h : valuePosition hG hs c p = a) :
      fibre (levelEdgeMap (testEdge hG s (shrink (g := g) (atInput hij ha) rfl))).indexHom q =
        {p} := by
    obtain ⟨p', hp'⟩ := exists_fibre_testEdge_eq hG hs
      (f := shrink (g := g) (atInput hij ha) rfl) rfl q
    have hm := mem_fibre.2 ((hidx a ha p q).2 h)
    rw [hp'] at hm
    exact hp'.trans (congrArg _ (Finset.mem_singleton.1 hm).symm)
  have hbij (a) (ha : positionMap π (σ.map (homOfLE hij)) a = some b) (p q)
      (h : valuePosition hG hs c p = a) := bijective_degreeClass _ (hfib a ha p q h)
    (isQuasiIsoAt_testEdge hG hs hR (f := shrink (g := g) (atInput hij ha) rfl) rfl
      (keepsAlgebra_id R z) (hfib a ha p q h))
  have hx (a) (ha : positionMap π (σ.map (homOfLE hij)) a = some b) :
      ∃ x, ξ a = ⟨s.app _ (testPart hG ⟨z, levelPart σ i a,
        g ≫ (SubOperation.toOperation σ).map (atInput hij ha)⟩).point, x⟩ := by
    have h := hξ a ha
    generalize ξ a = η at h
    obtain ⟨_, x⟩ := η
    subst h
    exact ⟨x, rfl⟩
  choose x hx using hx
  have key (y : ∀ p, VertexClass (s.app _ (testPart hG c).point) p) (a)
      (ha : positionMap π (σ.map (homOfLE hij)) a = some b) :
      Takes (testEdge hG s (shrink (g := g) (atInput hij ha) rfl)) ⟨_, y⟩ (ξ a) ↔
        ∀ p q, valuePosition hG hs c p = a → ∀ h : fibre (levelEdgeMap (testEdge hG s
          (shrink (g := g) (atInput hij ha) rfl))).indexHom q = {p},
            (⟨(y p).1, unaryClass _ q h _ (y p).2⟩ : DegreeClass _) = x a ha q := by
    refine ⟨fun ⟨y', h₁, h₂⟩ p q hpq h => ?_, fun H => ⟨y, rfl, (hx a ha).trans
      (congrArg (ClassTuple.mk _) (funext fun q => ?_))⟩⟩
    · cases h₁
      have h₃ := congrFun (eq_of_heq (ClassTuple.mk.inj ((hx a ha).symm.trans h₂)).2) q
      exact (degreeValue_of_fibre_eq _ _ h y).symm.trans h₃.symm
    · obtain ⟨p, hp'⟩ := exists_fibre_testEdge_eq hG hs
        (f := shrink (g := g) (atInput hij ha) rfl) rfl q
      have hpa := (hidx a ha p q).1 (mem_fibre.1 (hp' ▸ Finset.mem_singleton_self p))
      exact (H p q hpa hp').symm.trans (degreeValue_of_fibre_eq _ _ hp' y).symm
  choose q hq' using hex
  choose y hy using fun p => (hbij _ (hp p) p (q p) rfl).2 (x _ (hp p) (q p))
  refine ⟨⟨_, y⟩, ⟨rfl, fun a ha => (key y a ha).2 fun p q' hpa h => ?_⟩, ?_⟩
  · subst hpa
    obtain rfl : q' = q p := (valuePosition hG hs _).injective ((hq _ ha q').trans
      (hq _ ha (q p)).symm)
    exact hy p
  · rintro ⟨_, y'⟩ ⟨rfl, h'⟩
    refine congrArg (ClassTuple.mk _) (funext fun p => (hbij _ (hp p) p (q p) rfl).1 ?_)
    exact ((key y' _ (hp p)).1 (h' _ (hp p)) p (q p) rfl _).trans (hy p).symm

include hs hR in
/-- **Classes at the inputs of an operation have one value.** -/
theorem existsUnique_isValue {b : Fin (π.obj (σ.obj j)).card} {z : T}
    {g : o.obj z ⟶ (SubOperation.toOperation σ).obj (intervalPart σ hij b)}
    {ξ : Fin (π.obj (σ.obj i)).card → ClassTuple k}
    (hξ : ∀ a (ha : positionMap π (σ.map (homOfLE hij)) a = some b), (ξ a).vertex = s.app _
      (testPart hG ⟨z, levelPart σ i a,
        g ≫ (SubOperation.toOperation σ).map (atInput hij ha)⟩).point) :
    ∃! η : ClassTuple k, IsValue hG s hij b g ξ η := by
  obtain ⟨ζ, ⟨hζ, hin⟩, hu⟩ := existsUnique_inputs hG hs hR hij hξ
  obtain ⟨η, hη⟩ := exists_takes (testEdge hG s (shrink (g := g) (atOutput hij b) rfl)) hζ
  refine ⟨η, ⟨ζ, hin, hη⟩, fun η' ⟨ζ', hin', hη'⟩ => ?_⟩
  obtain rfl := hu ζ' ⟨hη'.source, hin'⟩
  exact hη'.unique hη

include hs hR in
/-- Values are unique. -/
theorem IsValue.unique {b : Fin (π.obj (σ.obj j)).card} {z : T}
    {g : o.obj z ⟶ (SubOperation.toOperation σ).obj (intervalPart σ hij b)}
    {ξ : Fin (π.obj (σ.obj i)).card → ClassTuple k} {η η' : ClassTuple k}
    (h : IsValue hG s hij b g ξ η) (h' : IsValue hG s hij b g ξ η') : η = η' := by
  obtain ⟨ζ, hin, hout⟩ := id h
  exact (existsUnique_isValue hG hs hR hij fun a ha => (hin a ha).target).unique h h'

omit [Algebra ℚ k] in
/-- The identity keeps classes. -/
theorem IsValue.eq_of_refl {i : Fin (n + 1)} {b : Fin (π.obj (σ.obj i)).card} {z : T}
    {g : o.obj z ⟶ (SubOperation.toOperation σ).obj (intervalPart σ (le_refl i) b)}
    {ξ : Fin (π.obj (σ.obj i)).card → ClassTuple k} {η : ClassTuple k}
    (h : IsValue hG s (le_refl i) b g ξ η) : η = ξ b := by
  obtain ⟨ζ, hin, hout⟩ := h
  exact hout.unique ((takes_shrink_congr hG rfl rfl).1 (hin b (positionMap_le_refl b)))

omit [Algebra ℚ k] in
include hs in
/-- The classes at an input have one degree. -/
theorem IsValue.exists_degree {b : Fin (π.obj (σ.obj j)).card} {z : T}
    {g : o.obj z ⟶ (SubOperation.toOperation σ).obj (intervalPart σ hij b)}
    {ξ : Fin (π.obj (σ.obj i)).card → ClassTuple k} {η : ClassTuple k}
    (h : IsValue hG s hij b g ξ η) : ∃ e : Fin (π.obj (σ.obj i)).card → ℤ,
      ∀ a, positionMap π (σ.map (homOfLE hij)) a = some b → ∀ p, ((ξ a).cls p).1 = e a := by
  obtain ⟨ζ, hin, hout⟩ := h
  have key (a) (ha : positionMap π (σ.map (homOfLE hij)) a = some b) :
      ∃ d, ∀ p, ((ξ a).cls p).1 = d := by
    have h := (hin a ha).target
    generalize ξ a = η at h
    obtain ⟨_, x⟩ := η
    subst h
    have hp := valuePosition_levelPart hG hs
      (g ≫ (SubOperation.toOperation σ).map (atInput hij ha))
    by_cases hne : Nonempty (Fin (vertexTuple (s.app _ (testPart hG ⟨z, levelPart σ i a,
        g ≫ (SubOperation.toOperation σ).map (atInput hij ha)⟩).point)).index.card)
    · obtain ⟨q⟩ := hne
      exact ⟨(x q).1, fun p => by
        rw [(valuePosition hG hs _).injective ((hp p).trans (hp q).symm)]⟩
    · exact ⟨0, fun p => (hne ⟨p⟩).elim⟩
  classical
  choose d hd using key
  exact ⟨fun a => if ha : positionMap π (σ.map (homOfLE hij)) a = some b then d a ha else 0,
    fun a ha p => (hd a ha p).trans (dif_pos ha).symm⟩

omit [Algebra ℚ k] in
/-- Sums over the positions of a value are sums over the inputs. -/
theorem sum_fibre_atOutput {b : Fin (π.obj (σ.obj j)).card} {z : T}
    (g : o.obj z ⟶ (SubOperation.toOperation σ).obj (intervalPart σ hij b))
    (e : Fin (π.obj (σ.obj i)).card → ℤ) (q) :
    ∑ p ∈ fibre (levelEdgeMap (testEdge hG s (shrink (g := g) (atOutput hij b) rfl))).indexHom q,
      e (valuePosition hG hs ⟨z, intervalPart σ hij b, g⟩ p) =
        ∑ a ∈ (intervalPart σ hij b).leaves, e a := by
  have h : fibre (levelEdgeMap (testEdge hG s (shrink (g := g) (atOutput hij b) rfl))).indexHom q =
      Finset.univ := Finset.eq_univ_of_forall fun p => mem_fibre.2
    ((indexHom_testEdge_eq_some_iff hG hs _).2 ((SubOperation.mem_leaves.1
      (valuePosition_mem hG hs ⟨z, intervalPart σ hij b, g⟩ p)).trans
        (congrArg some (valuePosition_levelPart hG hs _ q).symm)))
  rw [h, ← map_valuePosition hG hs ⟨z, intervalPart σ hij b, g⟩, Finset.sum_map]
  rfl

omit [Algebra ℚ k] in
include hs in
/-- **Signs of the classes at the inputs** of an operation come out of its value. -/
theorem IsValue.signs {b : Fin (π.obj (σ.obj j)).card} {z : T}
    {g : o.obj z ⟶ (SubOperation.toOperation σ).obj (intervalPart σ hij b)}
    {ξ : Fin (π.obj (σ.obj i)).card → ClassTuple k} {η : ClassTuple k}
    (h : IsValue hG s hij b g ξ η) (e : Fin (π.obj (σ.obj i)).card → ℤ) :
    IsValue hG s hij b g (fun a => (ξ a).smul (e a).negOnePow)
      (η.smul (∑ a ∈ (intervalPart σ hij b).leaves, e a).negOnePow) := by
  obtain ⟨ζ, hin, hout⟩ := h
  obtain ⟨x, rfl, -⟩ := id hout
  refine ⟨⟨_, fun p => (x p).smul (e (valuePosition hG hs _ p)).negOnePow⟩, fun a ha =>
    (hin a ha).signs _ fun q => ?_, hout.signs _ (sum_fibre_atOutput hG hs hij g e)⟩
  obtain ⟨p, hp⟩ := exists_fibre_testEdge_eq hG hs (f := shrink (g := g) (atInput hij ha) rfl) rfl q
  have h := (indexHom_testEdge_eq_some_iff hG hs _).1
    (mem_fibre.1 (hp ▸ Finset.mem_singleton_self p))
  rw [hp, Finset.sum_singleton]
  exact congrArg e ((Option.some_injective _ ((positionMap_le_refl _).symm.trans h)).trans
    (valuePosition_levelPart hG hs _ q))

omit [Algebra ℚ k] in
include hs in
/-- **The degree of a value** is the sum of the degrees at the inputs. -/
theorem IsValue.degree {b : Fin (π.obj (σ.obj j)).card} {z : T}
    {g : o.obj z ⟶ (SubOperation.toOperation σ).obj (intervalPart σ hij b)}
    {ξ : Fin (π.obj (σ.obj i)).card → ClassTuple k} {η : ClassTuple k}
    (h : IsValue hG s hij b g ξ η) {e : Fin (π.obj (σ.obj i)).card → ℤ}
    (he : ∀ a, positionMap π (σ.map (homOfLE hij)) a = some b → ∀ p, ((ξ a).cls p).1 = e a) (q) :
    (η.cls q).1 = ∑ a ∈ (intervalPart σ hij b).leaves, e a := by
  obtain ⟨ζ, hin, hout⟩ := h
  obtain ⟨x, rfl, -⟩ := id hout
  have hdeg := degree_eq_of_forall_takes hG hs (e := e) (x := x) fun a ha =>
    ⟨_, shrink (atInput hij (SubOperation.mem_leaves.1 ha)) rfl, _, rfl,
      hin a (SubOperation.mem_leaves.1 ha), he a (SubOperation.mem_leaves.1 ha), a,
      SubOperation.mem_leaves.2 (positionMap_le_refl a), positionMap_le_refl a⟩
  exact hout.degree (fun q => (Finset.sum_congr rfl fun p _ => hdeg p).trans
    (sum_fibre_atOutput hG hs hij g e q)) q

end SatakeTheory
