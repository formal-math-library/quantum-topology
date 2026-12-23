/-
Short exact sequences of ungraded complexes.
-/
import Canon.Lemmas.StableMappingClass.Closing.Systems

/-!
# Short exact sequences of complexes

Cones, products and chains with coefficients preserve short exact sequences, and a map of short
exact sequences whose outer maps are quasi-isomorphisms has one in the middle.
-/

noncomputable section

namespace StableMappingClass.Closing

open Finsupp

namespace Cx

/-- A short exact sequence of complexes. -/
structure ShortExact {A B C : Cx} (i : Hom A B) (π : Hom B C) : Prop where
  injective : Function.Injective i.f
  surjective : Function.Surjective π.f
  zero : ∀ a, π.f (i.f a) = 0
  exact : ∀ b, π.f b = 0 → ∃ a, i.f a = b

/-- The middle of a short exact sequence with acyclic ends is acyclic. -/
theorem ShortExact.acyclic {A B C : Cx} {i : Hom A B} {π : Hom B C} (h : ShortExact i π)
    (hA : Acyclic A) (hC : Acyclic C) : Acyclic B := by
  intro z hz
  obtain ⟨w', hw'⟩ := hC (π.f z) (by rw [← π.comm, hz, map_zero])
  obtain ⟨w, rfl⟩ := h.surjective w'
  obtain ⟨a, ha⟩ := h.exact (z - B.d w) (by rw [map_sub, π.comm, hw', sub_self])
  obtain ⟨u, hu⟩ := hA a (h.injective (by rw [i.comm, ha, map_sub, hz, B.d_d, sub_zero, map_zero]))
  exact ⟨i.f u + w, by rw [map_add, ← i.comm, hu, ha, sub_add_cancel]⟩

/-- The map of cones of a commutative square. -/
@[simps]
def coneMap {A B A' B' : Cx} {F : Hom A B} {F' : Hom A' B'} (a : Hom A A') (b : Hom B B')
    (h : ∀ x, F'.f (a.f x) = b.f (F.f x)) : Hom (cone F) (cone F') where
  f := a.f.prodMap b.f
  comm x := by
    obtain ⟨x, y⟩ := x
    refine Prod.ext ?_ ?_
    · change a.f (-A.d x) = -A'.d (a.f x)
      rw [map_neg, a.comm]
    · change b.f (F.f x + B.d y) = F'.f (a.f x) + B'.d (b.f y)
      rw [map_add, h, b.comm]

/-- Cones of a map of short exact sequences form one. -/
theorem ShortExact.cone {A B C A' B' C' : Cx} {i : Hom A B} {π : Hom B C} {i' : Hom A' B'}
    {π' : Hom B' C'} (h : ShortExact i π) (h' : ShortExact i' π') {a : Hom A A'} {b : Hom B B'}
    {c : Hom C C'} (hab : ∀ x, b.f (i.f x) = i'.f (a.f x))
    (hbc : ∀ x, c.f (π.f x) = π'.f (b.f x)) :
    ShortExact (coneMap (F := a) (F' := b) i i' hab) (coneMap (F := b) (F' := c) π π' hbc) where
  injective x y e := Prod.ext (h.injective (congrArg Prod.fst e))
    (h'.injective (congrArg Prod.snd e))
  surjective x := by
    obtain ⟨u, hu⟩ := h.surjective x.1
    obtain ⟨v, hv⟩ := h'.surjective x.2
    exact ⟨((u, v) : B × B'), Prod.ext hu hv⟩
  zero x := Prod.ext (h.zero x.1) (h'.zero x.2)
  exact x e := by
    obtain ⟨u, hu⟩ := h.exact x.1 (congrArg Prod.fst e)
    obtain ⟨v, hv⟩ := h'.exact x.2 (congrArg Prod.snd e)
    exact ⟨((u, v) : A × A'), Prod.ext hu hv⟩

/-- A map of short exact sequences with quasi-isomorphisms at the ends has one in the middle. -/
theorem ShortExact.qis {A B C A' B' C' : Cx} {i : Hom A B} {π : Hom B C} {i' : Hom A' B'}
    {π' : Hom B' C'} (h : ShortExact i π) (h' : ShortExact i' π') {a : Hom A A'} {b : Hom B B'}
    {c : Hom C C'} (hab : ∀ x, b.f (i.f x) = i'.f (a.f x))
    (hbc : ∀ x, c.f (π.f x) = π'.f (b.f x)) (ha : Qis a) (hc : Qis c) : Qis b :=
  (h.cone h' hab hbc).acyclic ha hc

/-- The map of products of a family of maps. -/
def piMap {ι : Type} {A B : ι → Cx} (F : ∀ i, Hom (A i) (B i)) :
    Hom (pi A) (pi B) where
  f := AddMonoidHom.pi fun i => (F i).f.comp (Pi.evalAddMonoidHom _ i)
  comm x := funext fun i => (F i).comm (x i)

/-- Products of short exact sequences are short exact. -/
theorem ShortExact.pi {ι : Type} {A B C : ι → Cx} {i : ∀ k, Hom (A k) (B k)}
    {π : ∀ k, Hom (B k) (C k)} (h : ∀ k, ShortExact (i k) (π k)) :
    ShortExact (piMap i) (piMap π) where
  injective x y e := funext fun k => (h k).injective (congrFun e k)
  surjective x := by
    choose u hu using fun k => (h k).surjective (x k)
    exact ⟨u, funext hu⟩
  zero x := funext fun k => (h k).zero (x k)
  exact x e := by
    choose u hu using fun k => (h k).exact (x k) (congrFun e k)
    exact ⟨u, funext hu⟩

/-- Products of quasi-isomorphisms are quasi-isomorphisms. -/
theorem Qis.pi {ι : Type} {A B : ι → Cx} {F : ∀ i, Hom (A i) (B i)} (h : ∀ i, Qis (F i)) :
    Qis (piMap F) := by
  refine Qis.mk (fun a ha b hb => ?_) fun b hb => ?_
  · choose u hu using fun i => (h i).injective (a i) (congrFun ha i) (b i) (congrFun hb i)
    exact ⟨u, funext hu⟩
  · choose u hu w hw using fun i => (h i).surjective (b i) (congrFun hb i)
    exact ⟨u, funext hu, w, funext hw⟩

/-- The same complex with the opposite differential. -/
@[reducible]
def negate (A : Cx) : Cx where
  carrier := A
  d := -A.d
  d_d x := by simp [A.d_d]

/-- The opposite of an acyclic complex is acyclic. -/
theorem Acyclic.negate {A : Cx} (h : Acyclic A) : Acyclic (negate A) := fun z hz => by
  obtain ⟨w, hw⟩ := h z (neg_eq_zero.1 hz)
  exact ⟨-w, by change -A.d (-w) = z; rw [map_neg, neg_neg, hw]⟩

/-- Cones of quasi-isomorphic maps are quasi-isomorphic. -/
theorem Qis.coneMap {A B A' B' : Cx} {F : Hom A B} {F' : Hom A' B'} {a : Hom A A'}
    {b : Hom B B'} (h : ∀ x, F'.f (a.f x) = b.f (F.f x)) (ha : Qis a) (hb : Qis b) :
    Qis (Cx.coneMap a b h) := by
  let i : Hom (Cx.cone b) (Cx.cone (Cx.coneMap (F := F) (F' := F') a b h)) :=
    { f := ((AddMonoidHom.inr A B).comp (AddMonoidHom.fst B B')).prod
        ((AddMonoidHom.inr A' B').comp (AddMonoidHom.snd B B'))
      comm := fun x => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp }
  let π : Hom (Cx.cone (Cx.coneMap (F := F) (F' := F') a b h)) (negate (Cx.cone a)) :=
    { f := ((AddMonoidHom.fst A B).comp (AddMonoidHom.fst (A × B) (A' × B'))).prod
        (-((AddMonoidHom.fst A' B').comp (AddMonoidHom.snd (A × B) (A' × B'))))
      comm := fun x => by
        refine Prod.ext ?_ ?_ <;> simp }
  refine ShortExact.acyclic (i := i) (π := π) ⟨fun x y e => ?_, fun x => ?_, fun x => ?_,
    fun x e => ?_⟩ hb (Acyclic.negate ha)
  · exact Prod.ext (congrArg (fun z => z.1.2) e) (congrArg (fun z => z.2.2) e)
  · exact ⟨((x.1, 0), (-x.2, 0)), Prod.ext rfl (neg_neg x.2)⟩
  · exact Prod.ext rfl (neg_zero (G := A'.carrier))
  · exact ⟨(x.1.2, x.2.2), Prod.ext (Prod.ext (congrArg Prod.fst e).symm rfl)
      (Prod.ext (neg_eq_zero.1 (congrArg Prod.snd e)).symm rfl)⟩

/-- A map conjugate to a quasi-isomorphism by quasi-isomorphisms is one. -/
theorem Qis.of_square {A B A' B' : Cx} {F : Hom A B} {F' : Hom A' B'} {a : Hom A A'}
    {b : Hom B B'} (h : ∀ x, F'.f (a.f x) = b.f (F.f x)) (ha : Qis a) (hb : Qis b)
    (hF' : Qis F') : Qis F := by
  have e : b.comp F = F'.comp a := Hom.ext (AddMonoidHom.ext fun x => (h x).symm)
  exact Qis.of_comp_left hb (e ▸ hF'.comp ha)

/-- The other end of a square of quasi-isomorphisms. -/
theorem Qis.of_square' {A B A' B' : Cx} {F : Hom A B} {F' : Hom A' B'} {a : Hom A A'}
    {b : Hom B B'} (h : ∀ x, F'.f (a.f x) = b.f (F.f x)) (ha : Qis a) (hb : Qis b)
    (hF : Qis F) : Qis F' := by
  have e : F'.comp a = b.comp F := Hom.ext (AddMonoidHom.ext fun x => h x)
  exact Qis.of_comp_right ha (e ▸ hb.comp hF)

end Cx

/-- Chains with coefficients preserve short exact sequences. -/
theorem shortExact_chains {G : Type} [Group G] {A B C : GCx G}
    (i : GHom (MonoidHom.id G) A B) (π : GHom (MonoidHom.id G) B C)
    (h : Cx.ShortExact i.hom π.hom) : Cx.ShortExact i.chains π.chains := by
  have hi : ∀ x j g, i.chains.f x j g = i.hom.f (x j g) := fun x j g => by
    change chainMapDeg (MonoidHom.id G) i.hom.f j (x j) g = _
    rw [chainMapDeg_id]; rfl
  have hπ : ∀ x j g, π.chains.f x j g = π.hom.f (x j g) := fun x j g => by
    change chainMapDeg (MonoidHom.id G) π.hom.f j (x j) g = _
    rw [chainMapDeg_id]; rfl
  classical
  constructor
  · intro x y e
    refine DFinsupp.ext fun j => Finsupp.ext fun g => h.injective ?_
    rw [← hi, ← hi, e]
  · intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add u v hu hv =>
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      exact ⟨a + b, map_add _ _ _⟩
    | of j v =>
      induction v using Finsupp.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add u v hu hv =>
        obtain ⟨a, ha⟩ := hu
        obtain ⟨b, hb⟩ := hv
        exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
      | single g c =>
        obtain ⟨b, rfl⟩ := h.surjective c
        exact ⟨(chainsLadder B).inc j (single g b), by rw [chains_gen]; rfl⟩
  · intro x
    refine DFinsupp.ext fun j => Finsupp.ext fun g => ?_
    rw [hπ, hi, h.zero]; rfl
  · intro x e
    choose u hu using fun j g => h.exact (x j g) (by rw [← hπ, e]; rfl)
    have hu0 : ∀ j g, u j g ≠ 0 → g ∈ (x j).support := fun j g hne =>
      Finsupp.mem_support_iff.2 fun h0 => hne (h.injective (by rw [hu, h0, map_zero]))
    let v : ∀ j, (Fin j → G) →₀ A.X.carrier := fun j =>
      Finsupp.onFinset (x j).support (u j) (hu0 j)
    refine ⟨DFinsupp.mk (DFinsupp.support x) fun j => v j,
      DFinsupp.ext fun j => Finsupp.ext fun g => ?_⟩
    rw [hi, DFinsupp.mk_apply]
    split_ifs with hj
    · exact hu j g
    · rw [DFinsupp.notMem_support_iff.1 hj]
      exact map_zero _

end StableMappingClass.Closing
