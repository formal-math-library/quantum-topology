import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Contract
import Mathlib.Algebra.DirectSum.Module

/-!
# Legged graphs with named legs

Two legs of a legged graph are put on a new vertex, or joined by an edge. With the legs named by
natural numbers, and the space of all such graphs the sum over the finite sets of names, these
operations satisfy the rules of `ChainRule`.

## Main definitions and results

* `Canon.FiniteType.LeggedGraph.fuseLegs`: a new vertex on two legs.
* `Canon.FiniteType.LeggedGraph.namedCls`: the class of a graph with named legs.
* `Canon.FiniteType.LeggedGraph.chainRule`: the operations on named legs as a `ChainRule`.
-/

namespace Canon.FiniteType.LeggedGraph

variable {V V' W L L' : Type}

/-- The graph with one more edge, between two further legs. -/
def addEdge (G : LeggedGraph V L) : LeggedGraph V (L ⊕ Fin 2) where
  mate := (Equiv.sumAssoc _ _ _).permCongr (G.mate.sumCongr Fin.revPerm)
  mate_mate p := by
    obtain ⟨p | k, rfl⟩ := (Equiv.sumAssoc (V × Fin 3) L (Fin 2)).surjective p <;>
      simp [Equiv.permCongr_apply, G.mate_mate]
  mate_ne p := by
    obtain ⟨p | k, rfl⟩ := (Equiv.sumAssoc (V × Fin 3) L (Fin 2)).surjective p
    · simpa [Equiv.permCongr_apply] using G.mate_ne p
    · fin_cases k <;> simp [Equiv.permCongr_apply]

theorem addEdge_mate_kept (G : LeggedGraph V L) (p : LeggedPort V L) :
    G.addEdge.mate (keptPort p) = keptPort (G.mate p) := by
  have h : ∀ q : LeggedPort V L, Equiv.sumAssoc (V × Fin 3) L (Fin 2) (.inl q) = keptPort q := by
    rintro (q | q) <;> rfl
  rw [← h, ← h]
  simp [addEdge, Equiv.permCongr_apply]

theorem addEdge_mate_new (G : LeggedGraph V L) (k : Fin 2) :
    G.addEdge.mate (.inr (.inr k)) = .inr (.inr k.rev) := by
  simp [addEdge, Equiv.permCongr_apply]

theorem addEdge_map (G : LeggedGraph V L) (g : LeggedPort V L ≃ LeggedPort W L') :
    (G.map g).addEdge = G.addEdge.map
      ((Equiv.sumAssoc _ _ _).symm.trans ((g.sumCongr (Equiv.refl (Fin 2))).trans
        (Equiv.sumAssoc _ _ _))) := by
  set e := (Equiv.sumAssoc (V × Fin 3) L (Fin 2)).symm.trans
    ((g.sumCongr (Equiv.refl (Fin 2))).trans (Equiv.sumAssoc _ _ _))
  have h : ∀ q, e (keptPort q) = keptPort (g q) := fun q => by
    rcases q with q | q <;> rcases hg : g _ with x | x <;> simp [e, keptPort, hg]
  have h' : ∀ k, e (.inr (.inr k)) = .inr (.inr k) := fun k => rfl
  refine eq_of_mate fun p => ?_
  obtain ⟨p, rfl⟩ := e.surjective p
  rw [map_mate]
  obtain ⟨p | k, rfl⟩ := (Equiv.sumAssoc (V × Fin 3) L (Fin 2)).surjective p
  · rw [show Equiv.sumAssoc (V × Fin 3) L (Fin 2) (.inl p) = keptPort p by rcases p <;> rfl, h,
      addEdge_mate_kept, addEdge_mate_kept, h, map_mate]
  · exact ((congrArg _ (h' k)).trans (addEdge_mate_new _ k)).trans
      ((congrArg e (addEdge_mate_new G k)).trans (h' _)).symm

/-- Exchanging the two further legs changes nothing. -/
theorem addEdge_mapLegs_rev (G : LeggedGraph V L) :
    G.addEdge.mapLegs ((Equiv.refl L).sumCongr Fin.revPerm) = G.addEdge := by
  refine eq_of_mate fun p => ?_
  obtain ⟨p, rfl⟩ := ((Equiv.refl (V × Fin 3)).sumCongr
    ((Equiv.refl L).sumCongr Fin.revPerm)).surjective p
  rw [mapLegs, map_mate]
  obtain ⟨p | k, rfl⟩ := (Equiv.sumAssoc (V × Fin 3) L (Fin 2)).surjective p
  · have h : ∀ q : LeggedPort V L, (Equiv.refl (V × Fin 3)).sumCongr
        ((Equiv.refl L).sumCongr Fin.revPerm) (keptPort q) = keptPort q := by
      rintro (q | q) <;> rfl
    rw [show Equiv.sumAssoc (V × Fin 3) L (Fin 2) (.inl p) = keptPort p by rcases p <;> rfl, h,
      addEdge_mate_kept, h]
  · change _ = G.addEdge.mate (.inr (.inr k.rev))
    rw [show Equiv.sumAssoc (V × Fin 3) L (Fin 2) (.inr k) = .inr (.inr k) from rfl,
      addEdge_mate_new, addEdge_mate_new]
    rfl

variable [DecidableEq L] [DecidableEq L']

/-- The ports of a graph with one more edge as those of the graph with the legs `a` and `c` on a
new vertex: `a` becomes its end `2`, `c` its end `1`, and the new edge runs from its end `0` to
the leg that takes the place of `c`. -/
def joinPorts {a c : L} (h : a ≠ c) :
    LeggedPort V (L ⊕ Fin 2) ≃ LeggedPort (V ⊕ Fin 1) {l : L // l ≠ a} where
  toFun
    | .inl (v, i) => .inl (.inl v, i)
    | .inr (.inl l) =>
      if ha : l = a then .inl (.inr 0, 2) else if l = c then .inl (.inr 0, 1) else .inr ⟨l, ha⟩
    | .inr (.inr k) => if k = 0 then .inl (.inr 0, 0) else .inr ⟨c, h.symm⟩
  invFun
    | .inl (.inl v, i) => .inl (v, i)
    | .inl (.inr _, i) => ![.inr (.inr 0), .inr (.inl c), .inr (.inl a)] i
    | .inr l => if (l : L) = c then .inr (.inr 1) else .inr (.inl l)
  left_inv := by
    rintro (⟨v, i⟩ | l | k)
    · rfl
    · by_cases ha : l = a
      · subst ha; simp
      · by_cases hc : l = c
        · subst hc; simp [h.symm]
        · simp [ha, hc]
    · fin_cases k <;> simp
  right_inv := by
    rintro (⟨v | w, i⟩ | l)
    · rfl
    · obtain rfl : w = 0 := Subsingleton.elim _ _
      fin_cases i <;> simp [h.symm]
    · by_cases hc : (l : L) = c
      · simp [hc]
        exact Subtype.ext hc.symm
      · simp [hc, l.2]

/-- The graph with the legs `a` and `c` on a new vertex, `c` naming the new leg. -/
def fuseLegs (G : LeggedGraph V L) {a c : L} (h : a ≠ c) :
    LeggedGraph (V ⊕ Fin 1) {l : L // l ≠ a} :=
  G.addEdge.map (joinPorts h)

variable {R : Type} [CommRing R] [Fintype V] [Fintype W] [Fintype L] [Fintype L']

omit [DecidableEq L'] [Fintype W] [Fintype V] [Fintype L] [Fintype L'] in
theorem fuseLegs_rewire (G : LeggedGraph V L) (e : V × Fin 3 ≃ W × Fin 3) {a c : L} (h : a ≠ c) :
    (G.rewire e).fuseLegs h = (G.fuseLegs h).rewire (sumPorts e (Equiv.refl _)) := by
  rw [fuseLegs, fuseLegs, rewire, rewire, addEdge_map, map_map, map_map]
  congr 1
  refine Equiv.ext fun p => ?_
  rcases p with ⟨v, i⟩ | l | k
  · rfl
  · by_cases ha : l = a
    · subst ha; simp [joinPorts]
    · by_cases hc : l = c
      · subst hc; simp [joinPorts, h.symm]
      · simp [joinPorts, ha, hc]
  · fin_cases k <;> simp [joinPorts]

variable (R) in
/-- A new vertex on two legs, on classes. -/
noncomputable def fuseLegsCls {a c : L} (h : a ≠ c) :
    LeggedSpace R L →ₗ[R] LeggedSpace R {l : L // l ≠ a} :=
  liftSpace R (fun _ G => cls R (G.fuseLegs h))
    (fun _ _ G σ => by
      rw [mapVertices, fuseLegs_rewire]
      refine Eq.trans ?_ (cls_mapVertices (G.fuseLegs h) (σ.sumCongr (Equiv.refl _)))
      rw [mapVertices]
      congr 2
      refine Equiv.ext fun ⟨x, i⟩ => ?_
      rcases x with x | x <;> simp)
    (fun _ G v s => by
      rw [fuseLegs_rewire]
      refine Eq.trans ?_ (cls_atVertex (G.fuseLegs h) (.inl v) s)
      congr 2
      refine Equiv.ext fun ⟨x, i⟩ => ?_
      rcases x with x | x
      · by_cases hx : x = v <;> simp [atVertex, hx]
      · simp [atVertex])
    (fun n G v w hne he => by
      have hs : sumPorts (ihxPerm v w) (Equiv.refl (Fin 1 × Fin 3)) =
          ihxPerm (Sum.inl v) (Sum.inl w) := by
        let incl (p : Fin n × Fin 3) : (Fin n ⊕ Fin 1) × Fin 3 := (.inl p.1, p.2)
        have hinj : Function.Injective incl :=
          fun p q h => Prod.ext (Sum.inl_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
        refine Equiv.ext fun ⟨x, i⟩ => ?_
        rcases x with x | x
        · change incl (Equiv.swap (v, 0) (v, 1) (Equiv.swap (v, 1) (w, 1) (x, i))) =
            Equiv.swap (incl (v, 0)) (incl (v, 1))
              (Equiv.swap (incl (v, 1)) (incl (w, 1)) (incl (x, i)))
          rw [hinj.swap_apply, hinj.swap_apply]
        · simp [ihxPerm, Equiv.swap_apply_of_ne_of_ne]
      rw [fuseLegs_rewire, fuseLegs_rewire, fuseLegs_rewire, hs]
      refine cls_ihx _ _ _ (fun h => hne (Sum.inl_injective h)) ?_
      have := map_mate (joinPorts h) G.addEdge (keptPort (.inl (v, 2)))
      rw [addEdge_mate_kept, he] at this
      exact this)

omit [DecidableEq L'] [Fintype L'] in
theorem fuseLegsCls_cls (G : LeggedGraph V L) {a c : L} (h : a ≠ c) :
    fuseLegsCls R h (cls R G) = cls R (G.fuseLegs h) := by
  rw [fuseLegsCls, liftSpace_cls _ _ _ _ G (Fintype.equivFin V), mapVertices, fuseLegs_rewire]
  refine Eq.trans ?_ (cls_mapVertices (G.fuseLegs h)
    ((Fintype.equivFin V).sumCongr (Equiv.refl _)))
  rw [mapVertices]
  congr 2
  refine Equiv.ext fun ⟨x, i⟩ => ?_
  rcases x with x | x <;> simp

section Named

/-- The legs, as the set of their names. -/
noncomputable def nameEquiv (n : L → ℕ) (hn : Function.Injective n) :
    L ≃ ↥(Finset.univ.image n) :=
  Equiv.ofBijective (fun l => ⟨n l, Finset.mem_image_of_mem n (Finset.mem_univ l)⟩)
    ⟨fun _ _ h => hn (congrArg Subtype.val h), fun ⟨_, hy⟩ => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨l, rfl⟩⟩

omit [DecidableEq L] [DecidableEq L'] [Fintype L'] in
@[simp]
theorem coe_nameEquiv (n : L → ℕ) (hn : Function.Injective n) (l : L) :
    (nameEquiv n hn l : ℕ) = n l := rfl

variable (R) in
/-- The space of legged graphs with named legs. -/
abbrev NamedSpace : Type := DirectSum (Finset ℕ) fun A => LeggedSpace R ↥A

variable (R) in
/-- The class of a graph with legs named by `n`, zero if two names agree. -/
noncomputable def namedCls (n : L → ℕ) : LeggedSpace R L →ₗ[R] NamedSpace R :=
  if hn : Function.Injective n then
    DirectSum.lof R (Finset ℕ) _ (Finset.univ.image n) ∘ₗ mapLegsCls R (nameEquiv n hn)
  else 0

omit [DecidableEq L'] [Fintype L'] [DecidableEq L] [Fintype L] in
theorem lof_mapLegsCls {A A' : Finset ℕ} (π : L ≃ ↥A) (π' : L ≃ ↥A') (h : ∀ l, (π l : ℕ) = π' l)
    (x : LeggedSpace R L) :
    (DirectSum.lof R (Finset ℕ) (fun A => LeggedSpace R ↥A) A (mapLegsCls R π x)) =
      DirectSum.lof R (Finset ℕ) _ A' (mapLegsCls R π' x) := by
  obtain rfl : A = A' := by
    ext y
    constructor <;> intro hy
    · have := (π' (π.symm ⟨y, hy⟩)).2
      rwa [← h, Equiv.apply_symm_apply] at this
    · have := (π (π'.symm ⟨y, hy⟩)).2
      rwa [h, Equiv.apply_symm_apply] at this
  rw [show π = π' from Equiv.ext fun l => Subtype.ext (h l)]

omit [DecidableEq L'] [DecidableEq L] in
theorem namedCls_mapLegsCls (e : L ≃ L') (n : L' → ℕ) (hn : Function.Injective n)
    (x : LeggedSpace R L) : namedCls R n (mapLegsCls R e x) = namedCls R (n ∘ e) x := by
  simp only [namedCls, dif_pos hn, dif_pos (hn.comp e.injective), LinearMap.comp_apply,
    mapLegsCls_trans]
  refine lof_mapLegsCls _ _ (fun l => ?_) x
  rfl

omit [DecidableEq L'] [Fintype L'] in
theorem lof_eq_namedCls (A : Finset ℕ) (x : LeggedSpace R ↥A) :
    DirectSum.lof R (Finset ℕ) (fun A => LeggedSpace R ↥A) A x = namedCls R Subtype.val x := by
  conv_lhs => rw [← mapLegsCls_refl x]
  rw [namedCls, dif_pos Subtype.val_injective, LinearMap.comp_apply]
  refine lof_mapLegsCls _ _ (fun l => ?_) x
  rfl

/-- Two maps from named graphs are equal if they agree on graphs. -/
theorem named_hom_ext {M : Type*} [AddCommGroup M] [Module R M] {f g : NamedSpace R →ₗ[R] M}
    (h : ∀ (A : Finset ℕ) (k : ℕ) (G : LeggedGraph (Fin k) ↥A),
      f (namedCls R Subtype.val (cls R G)) = g (namedCls R Subtype.val (cls R G))) : f = g := by
  refine DirectSum.linearMap_ext R fun A => hom_ext fun k G => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, lof_eq_namedCls]
  exact h A k G

variable {L₁ L₂ W₁ W₂ : Type} [Fintype L₁] [Fintype L₂] [Fintype W₁] [Fintype W₂]

omit [DecidableEq L] [DecidableEq L'] [Fintype L'] [Fintype V] [Fintype W] [Fintype L] in
/-- Two images of a graph that differ in the numbering and rotation of vertices and have the same
names at their legs have the same class. -/
theorem namedCls_map_eq (Γ : LeggedGraph V L) (g₁ : LeggedPort V L ≃ LeggedPort W₁ L₁)
    (g₂ : LeggedPort V L ≃ LeggedPort W₂ L₂) {n₁ : L₁ → ℕ} {n₂ : L₂ → ℕ}
    (hn₂ : Function.Injective n₂) (σ : W₁ ≃ W₂) (r : W₁ → Fin 3)
    (h : ∀ x, Sum.map id n₂ (g₂ x) = Sum.map (rotateVertices σ r) n₁ (g₁ x)) :
    namedCls R n₂ (cls R (Γ.map g₂)) = namedCls R n₁ (cls R (Γ.map g₁)) := by
  let P : LeggedPort W₁ L₁ ≃ LeggedPort W₂ L₂ := g₁.symm.trans g₂
  have hP : ∀ y, Sum.map id n₂ (P y) = Sum.map (rotateVertices σ r) n₁ y := fun y => by
    simpa [P] using h (g₁.symm y)
  have hleg : ∀ l, ∃ l', P (.inr l) = .inr l' ∧ n₂ l' = n₁ l := fun l => by
    rcases hl : P (.inr l) with q | l'
    · exact absurd (hl ▸ hP (.inr l)) (by simp)
    · exact ⟨l', rfl, by simpa [hl] using hP (.inr l)⟩
  choose τ hτ hτn using hleg
  have hτb : Function.Bijective τ := by
    refine ⟨fun l l' he => Sum.inr_injective (P.injective ((hτ l).trans (he ▸ (hτ l').symm))),
      fun l' => ?_⟩
    rcases hl : P.symm (.inr l') with q | l
    · have := hP (.inl q)
      rw [← hl, Equiv.apply_symm_apply, hl] at this
      simp at this
    · exact ⟨l, Sum.inr_injective ((hτ l).symm.trans (by rw [← hl, Equiv.apply_symm_apply]))⟩
  have hP' : P = (rotateVertices σ r).sumCongr (Equiv.ofBijective τ hτb) := by
    refine Equiv.ext fun y => ?_
    rcases y with q | l
    · rcases hq : P (.inl q) with q' | l'
      · simpa [hq] using hP (.inl q)
      · exact absurd (hq ▸ hP (.inl q)) (by simp)
    · exact hτ l
  have hg : Γ.map g₂ = ((Γ.map g₁).rewire (rotateVertices σ r)).mapLegs
      (Equiv.ofBijective τ hτb) := by
    rw [← map_sumCongr, ← hP', map_map]
    congr 1
    refine Equiv.ext fun x => ?_
    simp [P]
  rw [hg, ← mapLegsCls_cls, cls_rotateVertices, namedCls_mapLegsCls _ _ hn₂]
  congr 2
  exact funext hτn

variable [DecidableEq W₁]

omit [DecidableEq L] [DecidableEq L'] [Fintype L'] [Fintype V] [Fintype W] [Fintype L] in
/-- As `namedCls_map_eq`, one cyclic order being reversed. -/
theorem namedCls_map_eq_neg (Γ : LeggedGraph V L) (g₁ : LeggedPort V L ≃ LeggedPort W₁ L₁)
    (g₂ : LeggedPort V L ≃ LeggedPort W₂ L₂) {n₁ : L₁ → ℕ} {n₂ : L₂ → ℕ}
    (hn₂ : Function.Injective n₂) (w : W₁) (σ : W₁ ≃ W₂)
    (r : W₁ → Fin 3)
    (h : ∀ x, Sum.map id n₂ (g₂ x) = Sum.map
      (fun q => rotateVertices σ r (atVertex w (Equiv.swap 1 2) q)) n₁ (g₁ x)) :
    namedCls R n₂ (cls R (Γ.map g₂)) = -namedCls R n₁ (cls R (Γ.map g₁)) := by
  rw [namedCls_map_eq (n₁ := n₁) Γ
      (g₁.trans ((atVertex w (Equiv.swap 1 2)).sumCongr (Equiv.refl L₁))) g₂
      hn₂ σ r (fun x => by rw [h x]; rcases hg : g₁ x with q | l <;> simp [hg]),
    ← map_map]
  change namedCls R n₁ (cls R ((Γ.map g₁).rewire (atVertex w (Equiv.swap 1 2)))) = _
  rw [cls_flip, map_neg]

omit [DecidableEq L'] [Fintype L'] [Fintype V] [Fintype W] [DecidableEq W₁] [Fintype W₁]
  [Fintype L] in
/-- The names after a join. -/
theorem joinNames_injective {n : L → ℕ} (hn : Function.Injective n) (a c : L) :
    Function.Injective
      (fun l : {l : L // l ≠ a} => if (l : L) = c then min (n a) (n c) else n l) := by
  intro ⟨x, hx⟩ ⟨y, hy⟩ he
  simp only [] at he
  refine Subtype.ext ?_
  rcases min_choice (n a) (n c) with hm | hm <;> rw [hm] at he <;> split_ifs at he with h₁ h₂ h₂
  all_goals grind

variable (R) in
open Classical in
/-- A new vertex on the legs named `a` and `c`, the new leg named `min a c`. -/
noncomputable def joinNamed (a c : ℕ) : NamedSpace R →ₗ[R] NamedSpace R :=
  DirectSum.toModule R (Finset ℕ) _ fun A =>
    if h : a ∈ A ∧ c ∈ A ∧ a ≠ c then
      namedCls R (fun l : {l : ↥A // l ≠ ⟨a, h.1⟩} =>
          if (l : ↥A) = ⟨c, h.2.1⟩ then min a c else l.1.1)
        ∘ₗ fuseLegsCls R (a := (⟨a, h.1⟩ : ↥A)) (c := ⟨c, h.2.1⟩)
          (fun e => h.2.2 (congrArg Subtype.val e))
    else 0

omit [DecidableEq L'] [Fintype L'] [DecidableEq L] [DecidableEq W₁] [Fintype W₁] in
theorem joinNamed_of_not (n : L → ℕ) (x : LeggedSpace R L) {a c : ℕ}
    (h : (∀ l, n l ≠ a) ∨ (∀ l, n l ≠ c)) : joinNamed R a c (namedCls R n x) = 0 := by
  by_cases hn : Function.Injective n
  · rw [namedCls, dif_pos hn, LinearMap.comp_apply, joinNamed, DirectSum.toModule_lof, dif_neg,
      LinearMap.zero_apply]
    rintro ⟨ha, hc, -⟩
    obtain ⟨la, -, hla⟩ := Finset.mem_image.1 ha
    obtain ⟨lc, -, hlc⟩ := Finset.mem_image.1 hc
    exact h.elim (fun h => h la hla) (fun h => h lc hlc)
  · rw [namedCls, dif_neg hn, LinearMap.zero_apply, map_zero]

omit [DecidableEq W₁] [Fintype W₁] [Fintype W] [Fintype V] in
theorem fuseLegsCls_mapLegsCls (π : L ≃ L') {a c : L} (h : a ≠ c) (x : LeggedSpace R L) :
    fuseLegsCls R (π.injective.ne h) (mapLegsCls R π x) =
      mapLegsCls R (π.subtypeEquiv (p := fun l => l ≠ a) (q := fun l => l ≠ π a)
        fun _ => π.injective.ne_iff.symm) (fuseLegsCls R h x) := by
  refine LinearMap.congr_fun (f := fuseLegsCls R (π.injective.ne h) ∘ₗ mapLegsCls R π)
    (g := mapLegsCls R (π.subtypeEquiv (p := fun l => l ≠ a) (q := fun l => l ≠ π a)
        fun _ => π.injective.ne_iff.symm) ∘ₗ fuseLegsCls R h)
    (hom_ext fun k G => ?_) x
  simp only [LinearMap.comp_apply, mapLegsCls_cls, fuseLegsCls_cls]
  congr 1
  rw [fuseLegs, fuseLegs, mapLegs, mapLegs, addEdge_map, map_map, map_map]
  congr 1
  refine Equiv.ext fun p => ?_
  rcases p with ⟨v, i⟩ | l | j
  · rfl
  · by_cases ha : l = a
    · subst ha; simp [joinPorts]
    · by_cases hc : l = c
      · subst hc; simp [joinPorts, h.symm, π.injective.ne h.symm]
      · simp [joinPorts, ha, hc, π.injective.ne ha, π.injective.ne hc]
  · fin_cases j <;> simp [joinPorts]

omit [DecidableEq W₁] [Fintype W₁] [DecidableEq L'] [Fintype L'] in
theorem joinNamed_namedCls (n : L → ℕ) (hn : Function.Injective n) {la lc : L} (h : la ≠ lc)
    (x : LeggedSpace R L) :
    joinNamed R (n la) (n lc) (namedCls R n x) =
      namedCls R (fun l : {l : L // l ≠ la} => if (l : L) = lc then min (n la) (n lc) else n l)
        (fuseLegsCls R h x) := by
  rw [namedCls, dif_pos hn, LinearMap.comp_apply, joinNamed, DirectSum.toModule_lof, dif_pos
    ⟨Finset.mem_image_of_mem n (Finset.mem_univ la), Finset.mem_image_of_mem n (Finset.mem_univ lc),
      hn.ne h⟩, LinearMap.comp_apply]
  change namedCls R _ (fuseLegsCls R (a := nameEquiv n hn la) (c := nameEquiv n hn lc) _
    (mapLegsCls R (nameEquiv n hn) x)) = _
  rw [fuseLegsCls_mapLegsCls (nameEquiv n hn) h x]
  refine (namedCls_mapLegsCls _ _ ?_ _).trans ?_
  rotate_left
  · congr 2
    funext l
    change (if nameEquiv n hn (l : L) = nameEquiv n hn lc then min (n la) (n lc)
      else (nameEquiv n hn (l : L) : ℕ)) = _
    simp
  · intro x y e
    obtain ⟨x, rfl⟩ := ((nameEquiv n hn).subtypeEquiv
      (p := fun l => l ≠ la) (fun _ => (nameEquiv n hn).injective.ne_iff.symm)).surjective x
    obtain ⟨y, rfl⟩ := ((nameEquiv n hn).subtypeEquiv
      (p := fun l => l ≠ la) (fun _ => (nameEquiv n hn).injective.ne_iff.symm)).surjective y
    have := joinNames_injective hn la lc (a₁ := x) (a₂ := y)
    simp [Subtype.ext_iff, hn.eq_iff] at e this ⊢
    exact this e

variable (R) in
open Classical in
/-- An edge between the legs named `a` and `c` of a graph with no other legs. -/
noncomputable def contractNamed (a c : ℕ) : NamedSpace R →ₗ[R] LeggedSpace R Empty :=
  DirectSum.toModule R (Finset ℕ) _ fun A =>
    if h : ∃ e : ↥A ≃ Empty ⊕ Fin 2, (e.symm (.inr 0) : ℕ) = a ∧ (e.symm (.inr 1) : ℕ) = c then
      contractCls R ∘ₗ mapLegsCls R h.choose
    else 0

omit [DecidableEq W₁] [Fintype W₁] [DecidableEq L'] [Fintype L'] [DecidableEq L] in
theorem contractNamed_namedCls (n : L → ℕ) (hn : Function.Injective n) (e : L ≃ Empty ⊕ Fin 2)
    (x : LeggedSpace R L) :
    contractNamed R (n (e.symm (.inr 0))) (n (e.symm (.inr 1))) (namedCls R n x) =
      contractCls R (mapLegsCls R e x) := by
  rw [namedCls, dif_pos hn, LinearMap.comp_apply, contractNamed, DirectSum.toModule_lof]
  have hex : ∃ f : ↥(Finset.univ.image n) ≃ Empty ⊕ Fin 2,
      (f.symm (.inr 0) : ℕ) = n (e.symm (.inr 0)) ∧ (f.symm (.inr 1) : ℕ) = n (e.symm (.inr 1)) :=
    ⟨(nameEquiv n hn).symm.trans e, by simp, by simp⟩
  rw [dif_pos hex, LinearMap.comp_apply, mapLegsCls_trans]
  obtain ⟨h0, h1⟩ := hex.choose_spec
  refine congrArg (fun f => contractCls R (mapLegsCls R f x)) ?_
  apply Equiv.symm_bijective.injective
  refine Equiv.ext fun y => ?_
  rcases y with y | k
  · exact y.elim
  · rw [Equiv.symm_trans_apply, Equiv.symm_apply_eq]
    refine Subtype.ext ?_
    fin_cases k
    · exact h0
    · exact h1

omit [DecidableEq W₁] [Fintype W₁] [DecidableEq L'] [Fintype L'] [DecidableEq L] in
theorem contractNamed_of_not (n : L → ℕ) (x : LeggedSpace R L) {a c : ℕ}
    (h : ¬∃ e : L ≃ Empty ⊕ Fin 2, n (e.symm (.inr 0)) = a ∧ n (e.symm (.inr 1)) = c) :
    contractNamed R a c (namedCls R n x) = 0 := by
  by_cases hn : Function.Injective n
  · rw [namedCls, dif_pos hn, LinearMap.comp_apply, contractNamed, DirectSum.toModule_lof, dif_neg,
      LinearMap.zero_apply]
    rintro ⟨e, h0, h1⟩
    have hv : ∀ y : ↥(Finset.univ.image n), n ((nameEquiv n hn).symm y) = y := fun y =>
      congrArg Subtype.val ((nameEquiv n hn).apply_symm_apply y)
    exact h ⟨(nameEquiv n hn).trans e, (hv _).trans h0, (hv _).trans h1⟩
  · rw [namedCls, dif_neg hn, LinearMap.zero_apply, map_zero]

end Named

end Canon.FiniteType.LeggedGraph
