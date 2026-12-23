import Canon.Lemmas.SatakeTheory.Existence.ClassValues.OperationValues

/-!
# Values of operators that follow each other

At a test point the value of two operators that follow each other is the value of the second one at
values of the first, with the sign of regrouping the inputs.

## Main results

* `SatakeTheory.exists_isValue_comp`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Koszul
  LanglandsTheory LanglandsSpectral

namespace SatakeTheory

/-- The exponent of regrouping only depends on the order of the positions. -/
theorem crossing_map {p q p' q' : ℕ} {α : Fin p → Option (Fin q)} {α' : Fin p' → Option (Fin q')}
    (ι : Fin p ↪o Fin p') (κ : Fin q ↪o Fin q') {S : Finset (Fin p)}
    (h : ∀ a ∈ S, ∃ b, α a = some b ∧ α' (ι a) = some (κ b)) (v : Fin p' → ℤ) :
    crossing α S (fun a => v (ι a)) = crossing α' (S.map ι.toEmbedding) v := by
  simp only [crossing, Finset.sum_map]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨c, hc, hc'⟩ := h a ha
  obtain ⟨d, hd, hd'⟩ := h b hb
  refine if_congr ?_ rfl rfl
  rw [Crosses, Crosses]
  simp [hc, hc', hd, hd']

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {n : ℕ}
  {T : Type (u + 1)} [Category.{u} T] {o : T ⥤ Operation π} {σ : ComposableArrows O n}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {G : nerve (OperationTest o) ⟶ W}
  (hG : G ≫ ω = smallNerveMap (Comma.snd _ _)) {k : Type u} [CommRing k] [Algebra ℚ k]
  {s : partPoints ω σ ⟶ moduleFamily k} {i j l : Fin (n + 1)} (hij : i ≤ j) (hjl : j ≤ l)
  {β : W ⟶ DGAlgebra k} (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s)

omit [Algebra ℚ k] in
include hs in
/-- Degrees of classes are seen at maps that keep the level. -/
theorem degree_eq_of_forall_takes {c : PartTest o σ}
    {e : Fin (π.obj (σ.obj c.right.level)).card → ℤ}
    {x : ∀ p, VertexClass (s.app _ (testPart hG c).point) p}
    (h : ∀ a ∈ c.right.leaves, ∃ (c' : PartTest o σ) (f : c ⟶ c') (η : ClassTuple k),
      c.right.level = c'.right.level ∧ Takes (testEdge hG s f) ⟨_, x⟩ η ∧
      (∀ q, (η.cls q).1 = e a) ∧
      ∃ b ∈ c'.right.leaves, positionMap π (σ.map (homOfLE f.right.level_le)) a = some b) (p) :
    (x p).1 = e (valuePosition hG hs c p) := by
  obtain ⟨c', f, η, hl, hf, he, b, hb, hab⟩ := h _ (valuePosition_mem hG hs c p)
  obtain ⟨q, hq⟩ := exists_indexHom_testEdge_eq hG hs hb hab
  exact degree_eq_of_takes hG hs hl hf he hq

include hs in
/-- **Composites to a single input**, with the sign of regrouping. -/
theorem takes_testEdge_comp_smul {c c' c'' : PartTest o σ} {f : c ⟶ c'} {f' : c' ⟶ c''}
    {η θ : ClassTuple k} {x : ∀ p, VertexClass (s.app _ (testPart hG c).point) p}
    {e : Fin (π.obj (σ.obj c.right.level)).card → ℤ}
    (hx : ∀ p, (x p).1 = e (valuePosition hG hs c p))
    (hu : ∀ p q, (levelEdgeMap (testEdge hG s (f ≫ f'))).indexHom p = some q)
    (hf : Takes (testEdge hG s f) ⟨_, x⟩ η) (hf' : Takes (testEdge hG s f') η θ) :
    Takes (testEdge hG s (f ≫ f')) ⟨_, x⟩
      (θ.smul (crossing (positionMap π (σ.map (homOfLE f.right.level_le))) c.right.leaves
        e).negOnePow) := by
  obtain ⟨t⟩ := nonempty_compStruct_testPath hG f f'
  refine hf.comp_smul (t.map s) (fun l => congrArg _ ?_) hf'
  have h₁ : fibre (levelEdgeMap (testEdge hG s (f ≫ f'))).indexHom l = Finset.univ :=
    Finset.eq_univ_of_forall fun p => mem_fibre.2 (hu p l)
  rw [h₁, funext hx, ← map_valuePosition hG hs c]
  refine crossing_map (valuePosition hG hs c) (valuePosition hG hs c') (fun p _ => ?_) e
  have hp : ((levelEdgeMap (testEdge hG s f)).indexHom p).bind
      (levelEdgeMap (testEdge hG s f')).indexHom = some l :=
    (congrFun (levelEdgeMap_comp_indexHom (t.map s)) p).trans (hu p l)
  obtain ⟨q, hq, -⟩ := Option.bind_eq_some_iff.1 hp
  exact ⟨q, hq, (indexHom_testEdge_eq_some_iff hG hs f).1 hq⟩

include hs in
/-- Composites of maps to smaller parts at one test point, with the sign of regrouping. -/
theorem takes_shrink_comp_smul {z : T} {x y t : SubOperation π σ}
    {g : o.obj z ⟶ (SubOperation.toOperation σ).obj x} {h : x ⟶ y} {h' : y ⟶ t} {h'' : x ⟶ t}
    {g₁ : o.obj z ⟶ (SubOperation.toOperation σ).obj y}
    {g₂ g₂' : o.obj z ⟶ (SubOperation.toOperation σ).obj t}
    (w : g ≫ (SubOperation.toOperation σ).map h = g₁)
    (w' : g₁ ≫ (SubOperation.toOperation σ).map h' = g₂)
    (w'' : g ≫ (SubOperation.toOperation σ).map h'' = g₂')
    {v : ∀ p, VertexClass (s.app _ (testPart hG ⟨z, x, g⟩).point) p}
    {e : Fin (π.obj (σ.obj x.level)).card → ℤ}
    (hv : ∀ p, (v p).1 = e (valuePosition hG hs ⟨z, x, g⟩ p)) {a : Fin (π.obj (σ.obj t.level)).card}
    (ht : ∀ b ∈ t.leaves, b = a)
    (hx : ∀ b ∈ x.leaves, positionMap π (σ.map (homOfLE h''.level_le)) b = some a)
    {η θ : ClassTuple k} (e₁ : Takes (testEdge hG s (shrink h w)) ⟨_, v⟩ η)
    (e₂ : Takes (testEdge hG s (shrink h' w')) η θ) :
    Takes (testEdge hG s (shrink h'' w'')) ⟨_, v⟩ (θ.smul (crossing
      (positionMap π (σ.map (homOfLE h.level_le))) x.leaves e).negOnePow) := by
  have w₀ : g ≫ (SubOperation.toOperation σ).map (h ≫ h') = g₂ := by
    rw [Functor.map_comp, ← Category.assoc, w, w']
  refine (takes_shrink_congr hG w₀ w'').1 ?_
  rw [← shrink_comp h h' w w' w₀]
  refine takes_testEdge_comp_smul hG hs hv (fun p q => ?_) e₁ e₂
  refine (indexHom_testEdge_eq_some_iff hG hs _).2 ?_
  rw [ht _ (valuePosition_mem hG hs _ q)]
  exact hx _ (valuePosition_mem hG hs _ p)

include hs in
/-- **Operators that follow each other** have the values of the values, with the sign of regrouping
the inputs. -/
theorem exists_isValue_comp {c : Fin (π.obj (σ.obj l)).card} {z : T}
    {g : o.obj z ⟶ (SubOperation.toOperation σ).obj (intervalPart σ (hij.trans hjl) c)}
    {ξ : Fin (π.obj (σ.obj i)).card → ClassTuple k} {θ : ClassTuple k}
    (h : IsValue hG s (hij.trans hjl) c g ξ θ) {e : Fin (π.obj (σ.obj i)).card → ℤ}
    (he : ∀ a, positionMap π (σ.map (homOfLE (hij.trans hjl))) a = some c →
      ∀ p, ((ξ a).cls p).1 = e a) :
    ∃ η, (∀ b (hb : positionMap π (σ.map (homOfLE hjl)) b = some c),
        IsValue hG s hij b (g ≫ (SubOperation.toOperation σ).map (atFirst hij hjl hb)) ξ (η b)) ∧
      IsValue hG s hjl c (g ≫ (SubOperation.toOperation σ).map (atSecond hij hjl c)) η
        (θ.smul (crossing (positionMap π (σ.map (homOfLE hij)))
          (intervalPart σ (hij.trans hjl) c).leaves e).negOnePow) := by
  classical
  obtain ⟨ζ, hin, hout⟩ := h
  choose ζ₁ hζ₁ using fun b hb => exists_takes (testEdge hG s (shrink (g := g)
    (atFirst hij hjl (b := b) (c := c) hb) rfl)) hout.source
  choose η₁ hη₁ using fun b hb => exists_takes (testEdge hG s (shrink
    (g := g ≫ (SubOperation.toOperation σ).map (atFirst hij hjl hb)) (atOutput hij b) rfl))
      (hζ₁ b hb).target
  obtain ⟨κ, hκ⟩ := exists_takes (testEdge hG s (shrink (g := g) (atSecond hij hjl c) rfl))
    hout.source
  obtain ⟨η, hη⟩ : ∃ η : Fin (π.obj (σ.obj j)).card → ClassTuple k, ∀ b hb, η b = η₁ b hb :=
    ⟨fun b => if hb : positionMap π (σ.map (homOfLE hjl)) b = some c then η₁ b hb else ζ,
      fun b hb => dif_pos hb⟩
  refine ⟨η, fun b hb => ⟨ζ₁ b hb, fun a ha => ?_, by rw [hη]; exact hη₁ b hb⟩, κ,
    fun b hb => ?_, ?_⟩
  · have ha' : positionMap π (σ.map (homOfLE (hij.trans hjl))) a = some c := by
      rw [← SubOperation.map_map hij hjl, positionMap_comp, ha, Option.bind_some, hb]
    exact takes_shrink_of_comp hG hs rfl rfl rfl (Or.inl rfl) (hζ₁ b hb) (hin a ha')
  · have : Takes (testEdge hG s (shrink (g := g) (atFirst hij hjl hb ≫ atOutput hij b) rfl)) ζ
        (η₁ b hb) :=
      takes_shrink_comp hG hs (h := atFirst hij hjl hb) (h' := atOutput hij b) rfl rfl rfl
        (Or.inl rfl) (hζ₁ b hb) (hη₁ b hb)
    rw [hη b hb]
    refine takes_shrink_of_comp hG hs (h := atSecond hij hjl c)
      (h'' := atFirst hij hjl hb ≫ atOutput hij b) rfl rfl rfl (Or.inr rfl) hκ ?_
    exact this
  · obtain ⟨x, rfl, -⟩ := id hout
    obtain ⟨θ', hθ'⟩ := exists_takes (testEdge hG s (shrink
      (g := g ≫ (SubOperation.toOperation σ).map (atSecond hij hjl c)) (atOutput hjl c) rfl))
        hκ.target
    have hc : ∀ a ∈ (levelPart σ l c).leaves, a = c := fun a ha =>
      Option.some_injective _ ((positionMap_le_refl a).symm.trans (SubOperation.mem_leaves.1 ha))
    have hdeg := degree_eq_of_forall_takes hG hs (e := e) (x := x) fun a ha =>
      ⟨_, shrink (atInput (hij.trans hjl) (SubOperation.mem_leaves.1 ha)) rfl, _, rfl,
        hin a (SubOperation.mem_leaves.1 ha), he a (SubOperation.mem_leaves.1 ha), a,
        SubOperation.mem_leaves.2 (positionMap_le_refl a), positionMap_le_refl a⟩
    have h₃ := takes_shrink_comp_smul hG hs (h'' := atOutput (hij.trans hjl) c) rfl rfl rfl hdeg
      hc (fun b hb => SubOperation.mem_leaves.1 hb) hκ hθ'
    rw [← h₃.unique hout, ClassTuple.smul_smul, Int.units_mul_self, ClassTuple.smul_one]
    exact hθ'

end SatakeTheory
