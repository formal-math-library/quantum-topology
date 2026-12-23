/-
The cells of the homotopy colimit of a diagram on the category `2^n_+`.
-/
import Canon.Lemmas.HomotopyCoherent.HocolimMapInjective
import Canon.Lemmas.StatementNotions.KhovanovFlow.ChainFacet
import Canon.Lemmas.StatementNotions.KhovanovFlow.CubePlusChain

/-!
# The cells of a homotopy colimit over the cube

Let `H` be a homotopy coherent diagram on the category `2^n_+`. The points of its homotopy colimit
given by the sequences of morphisms from a vertex `u` to an object `z` depend only on the last
parameter, on the point of the permutohedron that belongs to the sequence with its other parameters,
and on the point of the space at `u`. So they form a cell: the image of the product of `[0, 1]`, a
permutohedron and the space at `u`.

## Main definitions

* `StatementNotions.KhovanovFlow.chainCell H u z h`: the map of the cell.

## Main results

* `StatementNotions.KhovanovFlow.chainCell_eq`: its value at the point of a sequence.
-/

universe w

open CategoryTheory Burnside Burnside.CubePlus HomotopyCoherentDiagram

namespace StatementNotions.KhovanovFlow

variable {n : ℕ} {X : CubePlus n → Type w} [∀ c, TopologicalSpace (X c)] {pt : ∀ c, X c}
  (H : HomotopyCoherentDiagram X pt)

/-- The point of a permutohedron that belongs to a sequence of morphisms of `2^n_+` with
parameters. -/
noncomputable def plusPoint {u : Cube n} {z : CubePlus n} (p : Quiver.Path (vertex u) z)
    (t : ℕ → unitInterval) : permutohedron (dropped u (toVertex z)) :=
  ⟨chainPoint ((toCube n).toPrefunctor.mapPath p) t,
    chainPoint_mem_permutohedron ((toCube n).toPrefunctor.mapPath p) t⟩

/-- The point of the permutohedron is continuous in the parameters. -/
theorem continuous_plusPoint {u : Cube n} {z : CubePlus n} (p : Quiver.Path (vertex u) z) :
    Continuous (plusPoint p) :=
  (continuous_chainPoint ((toCube n).toPrefunctor.mapPath p)).subtype_mk _

/-- A point of the permutohedron is the point of a sequence of non-identity morphisms with a given
last parameter, whose other parameters are less than `1`. -/
theorem exists_plusPoint_eq {u : Cube n} {z : CubePlus n} (f : vertex u ⟶ z) (hf : vertex u ≠ z)
    (r : unitInterval) (x : permutohedron (dropped u (toVertex z))) :
    ∃ (p : Quiver.Path (vertex u) z) (t : ℕ → unitInterval), NoIdentity p ∧ 0 < p.length ∧
      (∀ j, j + 1 < p.length → t j ≠ 1) ∧ plusPoint p t = x ∧ t (p.length - 1) = r := by
  obtain ⟨p, t, hp, ht, hx⟩ :=
    exists_chainPoint_eq (u := u) (v := toVertex z) ((toCube n).map f) x.2
  have h0 : 0 < p.length := by
    refine Nat.pos_of_ne_zero fun h => ?_
    exact map_toCube_ne_eqToHom f (fun h _ => hf h) (Quiver.Path.eq_of_length_zero p h)
      (Subsingleton.elim _ _)
  obtain ⟨q, hq, rfl⟩ := exists_mapPath_eq p hp h0
  have hl := length_mapPath q
  have h : ∀ j, j + 1 < q.length → Function.update t (q.length - 1) r j = t j := fun j hj =>
    Function.update_of_ne (by omega) _ _
  exact ⟨q, Function.update t (q.length - 1) r, hq, h0.trans_eq hl,
    fun j hj => h j hj ▸ ht j (hj.trans_eq hl.symm),
    Subtype.ext (Eq.trans (chainPoint_congr _ fun j hj => h j (hj.trans_eq hl)) hx),
    Function.update_self _ _ _⟩

/-- Where the parameter between `f` and `g` is `1`, the two morphisms may be composed without a
change of the point. -/
theorem plusPoint_contract {u : Cube n} {x y z z' : CubePlus n} (p : Quiver.Path (vertex u) x)
    (f : x ⟶ y) (g : y ⟶ z) (q : Quiver.Path z z') (t : ℕ → unitInterval) (ht : t p.length = 1) :
    plusPoint ((p.cons f).comp (g.toPath.comp q)) t =
      plusPoint ((p.cons (f ≫ g)).comp q) (skip p.length t) := by
  refine Subtype.ext ?_
  have h := chainPoint_contract ((toCube n).toPrefunctor.mapPath p) ((toCube n).map f)
    ((toCube n).map g) ((toCube n).toPrefunctor.mapPath q) t (by rw [length_mapPath]; exact ht)
  rw [length_mapPath] at h
  change chainPoint ((toCube n).toPrefunctor.mapPath _) t =
    chainPoint ((toCube n).toPrefunctor.mapPath _) _
  rw [Prefunctor.mapPath_comp, Prefunctor.mapPath_comp, Prefunctor.mapPath_comp]
  exact h

/-- A point of the homotopy colimit given by a sequence of non-identity morphisms is given by such a
sequence with the same ends, the same last parameter and the same point of the permutohedron, whose
other parameters are not `1`. -/
theorem exists_ne_one (m : ℕ) : ∀ {u : Cube n} {z : CubePlus n} (p : Quiver.Path (vertex u) z)
    (t : ℕ → unitInterval), p.length = m → NoIdentity p →
    ∃ (q : Quiver.Path (vertex u) z) (s : ℕ → unitInterval), NoIdentity q ∧
      (0 < p.length → 0 < q.length) ∧ (∀ j, j + 1 < q.length → s j ≠ 1) ∧
      plusPoint q s = plusPoint p t ∧ s (q.length - 1) = t (p.length - 1) ∧
      ∀ a, Hocolim.mk H q (fun j => s j) a = Hocolim.mk H p (fun j => t j) a := by
  induction m with
  | zero =>
    intro u z p t hm hp
    exact ⟨p, t, hp, id, fun j hj => by omega, rfl, rfl, fun _ => rfl⟩
  | succ m ih =>
    intro u z p t hm hp
    by_cases h : ∀ j, j + 1 < p.length → t j ≠ 1
    · exact ⟨p, t, hp, id, h, rfl, rfl, fun _ => rfl⟩
    · obtain ⟨j, hj, ht⟩ : ∃ j, j + 1 < p.length ∧ t j = 1 := by
        simpa only [not_forall, not_not, exists_prop] using h
      obtain ⟨x, y, p₁, f, q₁, rfl, rfl⟩ := exists_eq_cons_comp p j (by omega)
      have hl : ((p₁.cons f).comp q₁).length = p₁.length + 1 + q₁.length := by
        rw [Quiver.Path.length_comp, Quiver.Path.length_cons]
      obtain ⟨y', g, q, rfl⟩ := exists_eq_toPath_comp q₁ (by omega)
      have hl' : (g.toPath.comp q).length = 1 + q.length := by
        rw [Quiver.Path.length_comp, Quiver.Path.length_toPath]
      have hl'' : ((p₁.cons (f ≫ g)).comp q).length = p₁.length + 1 + q.length := by
        rw [Quiver.Path.length_comp, Quiver.Path.length_cons]
      obtain ⟨q', s, h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih ((p₁.cons (f ≫ g)).comp q) (skip p₁.length t)
        (by omega) (ChainLengthLE.noIdentity_contract (CubePlus.chainLengthLE n) p₁ f g q hp)
      refine ⟨q', s, h₁, fun _ => h₂ (by omega), h₃,
        h₄.trans (plusPoint_contract p₁ f g q t ht).symm, ?_, fun a =>
        (h₆ a).trans (Hocolim.mk_one H p₁ f g q t a ht).symm⟩
      rw [h₅, Burnside.skip_of_le t (by omega)]
      exact congrArg t (by omega)

/-- **The points of a sequence of morphisms in the homotopy colimit** depend only on the last
parameter and on the point of the permutohedron. -/
theorem mk_eq_of_plusPoint_eq {u : Cube n} {z : CubePlus n} (p p' : Quiver.Path (vertex u) z)
    (t t' : ℕ → unitInterval) (hp : NoIdentity p) (hp' : NoIdentity p')
    (h : plusPoint p t = plusPoint p' t') (hl : t (p.length - 1) = t' (p'.length - 1))
    (a : X (vertex u)) :
    Hocolim.mk H p (fun j => t j) a = Hocolim.mk H p' (fun j => t' j) a := by
  obtain ⟨q, s, hq, -, hs, h₁, h₂, h₃⟩ := exists_ne_one H _ p t rfl hp
  obtain ⟨q', s', hq', -, hs', h₁', h₂', h₃'⟩ := exists_ne_one H _ p' t' rfl hp'
  have h₄ := eq_of_chainPoint_eq _ _ s s' (noIdentity_mapPath q hq) (noIdentity_mapPath q' hq')
    (by rwa [length_mapPath]) (by rwa [length_mapPath])
    (congrArg Subtype.val (h₁.trans (h.trans h₁'.symm)))
  obtain rfl := eq_of_mapPath_eq q q' hq hq' h₄.1
  rw [← h₃, ← h₃']
  refine congrArg (fun r : Fin q.length → unitInterval => Hocolim.mk H q r a) (funext fun j => ?_)
  rcases Nat.lt_or_ge (j + 1) q.length with hj | hj
  · exact h₄.2 j (by rwa [length_mapPath])
  · have := j.2
    rw [show (j : ℕ) = q.length - 1 by omega, h₂, h₂', hl]

/-- The sequences of non-identity morphisms from `u` to `z`, with parameters and with a point of the
space at `u`. -/
abbrev CellSource (X : CubePlus n → Type w) (u : Cube n) (z : CubePlus n) : Type w :=
  Σ _ : {p : Quiver.Path (vertex u) z // NoIdentity p}, (ℕ → unitInterval) × X (vertex u)

/-- The last parameter, the point of the permutohedron and the point of the space at `u`. -/
noncomputable def cellCoordinates (X : CubePlus n → Type w) [∀ c, TopologicalSpace (X c)]
    (u : Cube n) (z : CubePlus n) : C(CellSource X u z,
      (unitInterval × permutohedron (dropped u (toVertex z))) × X (vertex u)) :=
  ⟨fun c => ((c.2.1 (c.1.1.length - 1), plusPoint c.1.1 c.2.1), c.2.2), continuous_sigma fun p =>
    (((continuous_apply (p.1.length - 1)).comp continuous_fst).prodMk
      ((continuous_plusPoint p.1).comp continuous_fst)).prodMk continuous_snd⟩

/-- All coordinates occur, if there is a non-identity morphism from `u` to `z`. -/
theorem surjective_cellCoordinates {u : Cube n} {z : CubePlus n} (f : vertex u ⟶ z)
    (hf : vertex u ≠ z) : Function.Surjective (cellCoordinates X u z) := by
  rintro ⟨⟨r, x⟩, a⟩
  obtain ⟨p, t, hp, -, -, rfl, rfl⟩ := exists_plusPoint_eq f hf r x
  exact ⟨⟨⟨p, hp⟩, (t, a)⟩, rfl⟩

/-- There are finitely many sequences of non-identity morphisms from `u` to `z`. -/
instance finite_noIdentity (u : Cube n) (z : CubePlus n) :
    Finite {p : Quiver.Path (vertex u) z // NoIdentity p} := by
  have := Hocolim.finite_noIdentity_paths (CubePlus.chainLengthLE n)
  refine Finite.of_injective (fun p => (⟨⟨vertex u, z, p.1⟩, p.2⟩ :
    {s : Σ (x : CubePlus n) (y : CubePlus n), Quiver.Path x y // NoIdentity s.2.2}))
    fun p p' h => ?_
  have h₁ := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  exact Subtype.ext (eq_of_heq (Sigma.mk.inj h₁).2)

/-- The points of the homotopy colimit of the sequences of non-identity morphisms from `u` to
`z`. -/
noncomputable def cellMk (u : Cube n) (z : CubePlus n) : C(CellSource X u z, (Hocolim H).right) :=
  ⟨fun c => Hocolim.mk H c.1.1 (fun j => c.2.1 j) c.2.2, continuous_sigma fun p => by
    have h : Continuous fun q : (ℕ → unitInterval) × X (vertex u) =>
        ((fun j : Fin p.1.length => q.1 j), q.2) := by fun_prop
    exact (Hocolim.continuous_mk H p.1).comp h⟩

/-- The points of the homotopy colimit depend only on the coordinates. -/
theorem factorsThrough_cellMk (u : Cube n) (z : CubePlus n) :
    Function.FactorsThrough (cellMk H u z) (cellCoordinates X u z) := by
  rintro ⟨⟨p, hp⟩, t, a⟩ ⟨⟨p', hp'⟩, t', a'⟩ h
  obtain rfl : a = a' := congrArg Prod.snd h
  exact mk_eq_of_plusPoint_eq H p p' t t' hp hp' (congrArg (fun y => y.1.2) h)
    (congrArg (fun y => y.1.1) h) a

section Cell

variable [∀ c, T2Space (X c)] [∀ c, CompactSpace (X c)]

/-- The coordinates are a quotient map. -/
theorem isQuotientMap_cellCoordinates {u : Cube n} {z : CubePlus n} (f : vertex u ⟶ z)
    (hf : vertex u ≠ z) : Topology.IsQuotientMap (cellCoordinates X u z) :=
  (cellCoordinates X u z).continuous.isClosedMap.isQuotientMap (cellCoordinates X u z).continuous
    (surjective_cellCoordinates f hf)

/-- **The map of a cell of the homotopy colimit**: a number in `[0, 1]`, a point of the
permutohedron on the coordinates that drop from `u` to `z` and a point of the space at `u` go to the
point of the homotopy colimit given by a sequence of morphisms with these coordinates. -/
noncomputable def chainCell {u : Cube n} {z : CubePlus n} (f : vertex u ⟶ z) (hf : vertex u ≠ z) :
    C((unitInterval × permutohedron (dropped u (toVertex z))) × X (vertex u), (Hocolim H).right) :=
  (isQuotientMap_cellCoordinates f hf).lift (cellMk H u z) (factorsThrough_cellMk H u z)

/-- The value of the map of a cell at the coordinates of a sequence of morphisms. -/
theorem chainCell_eq {u : Cube n} {z : CubePlus n} (f : vertex u ⟶ z) (hf : vertex u ≠ z)
    {p : Quiver.Path (vertex u) z} (hp : NoIdentity p) {t : ℕ → unitInterval} {r : unitInterval}
    {x : permutohedron (dropped u (toVertex z))} (hr : t (p.length - 1) = r)
    (hx : plusPoint p t = x) (a : X (vertex u)) :
    chainCell H f hf ((r, x), a) = Hocolim.mk H p (fun j => t j) a := by
  subst hr hx
  exact DFunLike.congr_fun ((isQuotientMap_cellCoordinates f hf).lift_comp (cellMk H u z)
    (factorsThrough_cellMk H u z)) ⟨⟨p, hp⟩, (t, a)⟩

/-- The points of a cell over a base point are the base point. -/
theorem chainCell_pt {u : Cube n} {z : CubePlus n} (f : vertex u ⟶ z) (hf : vertex u ≠ z)
    (r : unitInterval) (x : permutohedron (dropped u (toVertex z))) :
    chainCell H f hf ((r, x), pt (vertex u)) = (Hocolim H).pt := by
  obtain ⟨p, t, hp, -, -, rfl, rfl⟩ := exists_plusPoint_eq f hf r x
  rw [chainCell_eq H f hf hp rfl rfl]
  exact Hocolim.mk_base H p _

/-- The points of a cell with the number `0` are the images of the points of the space at `u` under
the maps of the diagram. -/
theorem chainCell_zero {u : Cube n} {z : CubePlus n} (f : vertex u ⟶ z) (hf : vertex u ≠ z)
    (p : Quiver.Path (vertex u) z) (hp : NoIdentity p) (t : ℕ → unitInterval) (a : X (vertex u)) :
    chainCell H f hf ((0, plusPoint p t), a) =
      Hocolim.mk H (Quiver.Path.nil : Quiver.Path z z) (fun j => j.elim0)
        (H.map p (fun j => t j, a)) := by
  cases p with
  | nil => exact absurd rfl hf
  | cons p g =>
    have h : plusPoint (p.cons g) t = plusPoint (p.cons g) (Function.update t p.length 0) :=
      Subtype.ext (chainPoint_congr _ fun j hj => by
        rw [length_mapPath, Quiver.Path.length_cons] at hj
        exact (Function.update_of_ne (by omega) _ _).symm)
    have h₁ : Function.update t p.length 0 ((p.cons g).length - 1) = 0 :=
      Function.update_self _ _ _
    refine (chainCell_eq H f hf hp h₁ h.symm a).trans ?_
    refine (Hocolim.mk_zero H p g Quiver.Path.nil (Function.update t p.length 0) a
      (Function.update_self _ _ _)).trans ?_
    refine (Hocolim.mk_nil_eq H _ _ _).trans (congrArg _ ?_)
    refine congrArg (fun s => H.map (p.cons g) (s, a)) (funext fun j => ?_)
    have := j.2
    exact Function.update_of_ne (by simp only [Quiver.Path.length_cons] at this; omega) _ _

/-- **The points of a cell over a facet of the permutohedron** are points of a smaller cell. -/
theorem chainCell_glue {u v : Cube n} {z : CubePlus n} (f : vertex u ⟶ z) (hf : vertex u ≠ z)
    (g : vertex v ⟶ z) (hg : vertex v ≠ z) {p : Quiver.Path (vertex u) (vertex v)}
    (hp : NoIdentity p) (h0 : 0 < p.length) (t : ℕ → unitInterval) (r : unitInterval)
    (y : permutohedron (dropped v (toVertex z))) (c : permutohedron (dropped u (toVertex z)))
    (hc : c.1 = glue (dropped u v) (dropped v (toVertex z)) (plusPoint p t) y)
    (a : X (vertex u)) :
    chainCell H f hf ((r, c), a) = chainCell H g hg ((r, y), H.map p (fun j => t j, a)) := by
  obtain ⟨q, s, hq, hq0, -, rfl, rfl⟩ := exists_plusPoint_eq g hg r y
  obtain ⟨τ, h₁, h₂, h₃, h₄⟩ := exists_chainPoint_comp_eq ((toCube n).toPrefunctor.mapPath p)
    ((toCube n).toPrefunctor.mapPath q) t s (by rwa [length_mapPath])
  rw [length_mapPath] at h₁ h₂ h₃
  have hx : plusPoint (p.comp q) τ = c := by
    refine Subtype.ext (Eq.trans ?_ hc.symm)
    change chainPoint ((toCube n).toPrefunctor.mapPath (p.comp q)) τ = _
    rw [Prefunctor.mapPath_comp]
    exact h₄
  have hr : τ ((p.comp q).length - 1) = s (q.length - 1) := by
    rw [Quiver.Path.length_comp, ← h₃]
    exact congrArg τ (by omega)
  rw [chainCell_eq H f hf ((noIdentity_comp p q).mpr ⟨hp, hq⟩) hr hx,
    chainCell_eq H g hg hq rfl rfl]
  cases p with
  | nil => exact absurd h0 (lt_irrefl 0)
  | cons p e =>
    refine (Hocolim.mk_zero H p e q τ a h₂).trans ?_
    refine congrArg₂ (Hocolim.mk H q) (funext fun j => h₃ j) ?_
    refine congrArg (fun s => H.map (p.cons e) (s, a)) (funext fun j => h₁ j ?_)
    have := j.2
    omega

end Cell

end StatementNotions.KhovanovFlow
