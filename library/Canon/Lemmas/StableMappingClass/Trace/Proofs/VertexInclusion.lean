import Canon.Lemmas.StableMappingClass.Trace.Proofs.ConeEdge

/-!
# The fibres over vertices include by isomorphisms in homology

For a family of objects with bounded times over a simplex and a vertex of it, traces along cones
carry the part of a tower over the simplex to those over the constant families at the vertex, before
and after. The composites are straight cylinders up to homotopy, so the fibre over the vertex
includes by an isomorphism in homology.

## Main results

* `StableMappingClass.Trace.isHomologyIso_vertex`
-/

open Bundle CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherBord CobordismProgram Set HigherCat
open CobordismProgram.Bisimplicial CobordismProgram.LongManifold
open StableMappingClass.TimeBounded StableMappingClass.GroupCompletion
open CobordismProgram.Descent
open SSet (baseChange.complex)

open scoped ContDiff Topology

noncomputable section

namespace StableMappingClass.Trace

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d l n : ℕ}

/-- The step from one to zero in the unit after `t`. -/
def stepDown (t : ℝ) (u : ℝ) : ℝ := 1 - middleStep (u - t)

/-- The step from zero to one in the unit after `t`. -/
def stepUp (t : ℝ) (u : ℝ) : ℝ := middleStep (u - t)

/-- The steps are smooth. -/
theorem contDiff_step (t : ℝ) : ContDiff ℝ ∞ (stepDown t) ∧ ContDiff ℝ ∞ (stepUp t) :=
  ⟨contDiff_const.sub (contDiff_middleStep.comp (contDiff_id.sub contDiff_const)),
    contDiff_middleStep.comp (contDiff_id.sub contDiff_const)⟩

/-- A smooth weight of the height alone. -/
theorem contDiff_heightWeight {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    ContDiff ℝ ∞ fun q : ℝ × (Fin (m + 1) → ℝ) => g q.1 :=
  hg.comp contDiff_fst

/-- Up to a third after `t` the step down is one and the step up zero. -/
theorem step_of_le {t u : ℝ} (h : 3 * (u - t) ≤ 1) : stepDown t u = 1 ∧ stepUp t u = 0 := by
  rw [stepDown, stepUp, middleStep_of_le h]
  simp

/-- From two thirds after `t` on the step down is zero and the step up one. -/
theorem step_of_ge {t u : ℝ} (h : 2 ≤ 3 * (u - t)) : stepDown t u = 0 ∧ stepUp t u = 1 := by
  rw [stepDown, stepUp, middleStep_of_ge h]
  simp

/-- The family with the manifolds of `A` pulled back along `g`, at the constant time `t`. -/
def constantFamily (A : CobObj F E d n) (g : Fin (l + 1) → Fin (n + 1)) (t : ℝ) :
    BoundedObj F E d l :=
  boundedObj (retime (A.pullback g)
    (ExtSimplex.isSmooth_const t : ExtSimplex.IsSmooth fun _ : ExtSimplex l => t))
    ⟨|t|, fun _ => le_rfl⟩

variable {K : SSet.{0}} {A : CobObj F E d n} {v : Fin (n + 1)} {p : K ⟶ Δ[n]}
  {b₀ b₁ b₂ : K ⟶ (boundedNerve F E d).obj (op ⦋0⦌)}

/-- The base of a constant family. -/
theorem objAt_constantFamily {m : ℕ} (A : CobObj F E d n) (g : Fin (m + 1) → Fin (n + 1)) (t : ℝ)
    {L : SimplexCategoryᵒᵖ} (κ : (Δ[m] : SSet.{0}).obj L) :
    (objAt (familyOf (constantFamily A g t)) κ).cylinder =
        (A.pullback (g ∘ simplexMap κ)).cylinder ∧
      ∀ s, (objAt (familyOf (constantFamily A g t)) κ).time s = t := by
  rw [objAt_familyOf]
  exact ⟨cylinder_pullback_pullback A g (simplexMap κ), fun _ => rfl⟩

variable {T : Tower (boundedNerve F E d)} (hZ : HasExtensions (boundedNerve F E d))

include hZ in
/-- Spliced weights give composites of precompositions. -/
theorem ConeFamily.precompose_comp (D : ConeFamily A v p b₀ b₁) (D' : ConeFamily A v p b₁ b₂)
    (D'' : ConeFamily A v p b₀ b₂)
    (hmid : ∀ L κ, D.startMap L κ = D'.stopMap L κ)
    (hfirst : ∀ L κ, D''.startMap L κ = D'.startMap L κ)
    (hlast : ∀ L κ, D''.stopMap L κ = D.stopMap L κ)
    (hlow : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L) s u, u ≤ (objAt b₁ κ).time s →
      ∀ᶠ u' in 𝓝 u, D''.weight L κ u' s.1 = D'.weight L κ u' s.1)
    (hhigh : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L) s u, (objAt b₁ κ).time s ≤ u →
      ∀ᶠ u' in 𝓝 u, D''.weight L κ u' s.1 = D.weight L κ u' s.1) :
    precompose (T.liftsUniquely_forget hZ) D.edge D.edge_tgt D.edge_src ≫
        precompose (T.liftsUniquely_forget hZ) D'.edge D'.edge_tgt D'.edge_src =
      precompose (T.liftsUniquely_forget hZ) D''.edge D''.edge_tgt D''.edge_src := by
  refine precompose_comp_of_graph hZ _ _ _ _ _ _ _ _ _ fun L κ => ?_
  have k₀ := D.pinnedBelow L κ
  rw [hmid] at k₀
  have n₀ := D''.pinnedBelow L κ
  rw [hfirst] at n₀
  have n₂ := D''.pinnedAbove L κ
  rw [hlast] at n₂
  exact congrArg some (congrArg Bordism.graph
    (coneBordism_comp (D'.cylinder_start L κ) (D'.cylinder_stop L κ) (D'.time_lt L κ)
      (D'.pinnedBelow L κ) (D'.pinnedAbove L κ) (hw := D'.contDiff_weight L κ)
      (D.cylinder_stop L κ) (D.time_lt L κ) (hw₂ := D.contDiff_weight L κ)
      (hw₃ := D''.contDiff_weight L κ) k₀ (D.pinnedAbove L κ) n₀ n₂ (hlow L κ)
      (hhigh L κ)) :).symm

variable {a : Δ[n] ⟶ (boundedNerve F E d).obj (op ⦋0⦌)}

/-- The times of the base of a family are the pullbacks of its times. -/
theorem time_objAt_familyOf (B : BoundedObj F E d n) {L : SimplexCategoryᵒᵖ}
    (κ : (Δ[n] : SSet.{0}).obj L) (s : ExtSimplex L.unop.len) :
    (objAt (familyOf B) κ).time s = B.obj.obj.time (ExtSimplex.map (simplexMap κ) s) := by
  rw [objAt_familyOf]
  rfl

section

variable (B : BoundedObj F E d n) (v : Fin (n + 1)) {C : ℝ} (hC : ∀ s, |B.obj.obj.time s| ≤ C)

/-- The family at the vertex, constant, two units before all the times. -/
abbrev lowerFamily (C : ℝ) : BoundedObj F E d n :=
  constantFamily B.obj.obj (fun _ : Fin (n + 1) => v) (-C - 2)

/-- The manifolds of the family at a constant time before all of its own. -/
abbrev bottomFamily (C : ℝ) : BoundedObj F E d n :=
  constantFamily B.obj.obj id (-C - 3)

/-- The family at the vertex, constant, after all the times. -/
abbrev upperFamily (C : ℝ) : BoundedObj F E d n :=
  constantFamily B.obj.obj (fun _ : Fin (n + 1) => v) (C + 1)

include hC in
/-- The bounds on the times of the family. -/
theorem time_bounds {L : SimplexCategoryᵒᵖ} (κ : (Δ[n] : SSet.{0}).obj L)
    (s : ExtSimplex L.unop.len) :
    -C ≤ (objAt (familyOf B) κ).time s ∧ (objAt (familyOf B) κ).time s ≤ C := by
  rw [time_objAt_familyOf]
  exact abs_le.1 (hC _)

/-- The base of the family at the vertex with constant time. -/
theorem objAt_vertexFamily (t : ℝ) {L : SimplexCategoryᵒᵖ} (κ : (Δ[n] : SSet.{0}).obj L) :
    (objAt (familyOf (constantFamily B.obj.obj (fun _ : Fin (n + 1) => v) t)) κ).cylinder =
        (B.obj.obj.pullback fun _ : Fin (L.unop.len + 1) => v).cylinder ∧
      ∀ s, (objAt (familyOf (constantFamily B.obj.obj (fun _ : Fin (n + 1) => v) t)) κ).time s =
        t :=
  objAt_constantFamily B.obj.obj (fun _ : Fin (n + 1) => v) t κ

/-- The base of the manifolds of the family at a constant time. -/
theorem objAt_levelFamily (t : ℝ) {L : SimplexCategoryᵒᵖ} (κ : (Δ[n] : SSet.{0}).obj L) :
    (objAt (familyOf (constantFamily B.obj.obj id t)) κ).cylinder =
        (B.obj.obj.pullback (simplexMap κ)).cylinder ∧
      ∀ s, (objAt (familyOf (constantFamily B.obj.obj id t)) κ).time s = t :=
  objAt_constantFamily B.obj.obj id t κ

/-- The traces from the vertex below up to the family. -/
def upFromVertex :
    ConeFamily B.obj.obj v (𝟙 _) (familyOf B) (familyOf (lowerFamily B v C)) where
  weight _ _ u _ := stepUp (-C - 2) u
  contDiff_weight _ _ := contDiff_heightWeight (contDiff_step _).2 _
  weight_map _ _ _ _ := rfl
  startMap L _ := fun _ => v
  stopMap L κ := simplexMap κ
  cylinder_start L κ := (objAt_vertexFamily B v _ κ).1.symm
  cylinder_stop L κ := congrArg CobObj.cylinder (objAt_familyOf B κ).symm
  time_lt L κ s := by
    rw [(objAt_vertexFamily B v _ κ).2 s]
    linarith [(time_bounds B hC κ s).1]
  pinnedBelow L κ := isPinnedBelow_conePath_zero (δ := 1 / 3) (by norm_num) fun s u hu =>
    (step_of_le (t := -C - 2) (by
      rw [(objAt_vertexFamily B v _ κ).2 s] at hu
      linarith)).2
  pinnedAbove L κ := isPinnedAbove_conePath_one (δ := 1 / 3) (by norm_num) fun s u hu =>
    (step_of_ge (t := -C - 2) (by linarith [(time_bounds B hC κ s).1])).2

/-- The traces from the lowest family up to the vertex. -/
def downToVertex :
    ConeFamily B.obj.obj v (𝟙 _) (familyOf (lowerFamily B v C)) (familyOf (bottomFamily B C)) where
  weight _ _ u _ := stepDown (-C - 3) u
  contDiff_weight _ _ := contDiff_heightWeight (contDiff_step _).1 _
  weight_map _ _ _ _ := rfl
  startMap L κ := simplexMap κ
  stopMap L _ := fun _ => v
  cylinder_start L κ := (objAt_levelFamily B _ κ).1.symm
  cylinder_stop L κ := (objAt_vertexFamily B v _ κ).1.symm
  time_lt L κ s := by
    rw [(objAt_levelFamily B _ κ).2 s, (objAt_vertexFamily B v _ κ).2 s]
    linarith
  pinnedBelow L κ := isPinnedBelow_conePath_one (δ := 1 / 3) (by norm_num) fun s u hu =>
    (step_of_le (t := -C - 3) (by
      rw [(objAt_levelFamily B _ κ).2 s] at hu
      linarith)).1
  pinnedAbove L κ := isPinnedAbove_conePath_zero (δ := 1 / 3) (by norm_num) fun s u hu =>
    (step_of_ge (t := -C - 3) (by
      rw [(objAt_vertexFamily B v _ κ).2 s] at hu
      linarith)).1

/-- The traces from the family up to the vertex above. -/
def downAbove :
    ConeFamily B.obj.obj v (𝟙 _) (familyOf (upperFamily B v C)) (familyOf B) where
  weight _ _ u _ := stepDown C u
  contDiff_weight _ _ := contDiff_heightWeight (contDiff_step _).1 _
  weight_map _ _ _ _ := rfl
  startMap L κ := simplexMap κ
  stopMap L _ := fun _ => v
  cylinder_start L κ := congrArg CobObj.cylinder (objAt_familyOf B κ).symm
  cylinder_stop L κ := (objAt_vertexFamily B v _ κ).1.symm
  time_lt L κ s := by
    rw [(objAt_vertexFamily B v _ κ).2 s]
    linarith [(time_bounds B hC κ s).2]
  pinnedBelow L κ := isPinnedBelow_conePath_one (δ := 1 / 3) (by norm_num) fun s u hu =>
    (step_of_le (t := C) (by linarith [(time_bounds B hC κ s).2])).1
  pinnedAbove L κ := isPinnedAbove_conePath_zero (δ := 1 / 3) (by norm_num) fun s u hu =>
    (step_of_ge (t := C) (by
      rw [(objAt_vertexFamily B v _ κ).2 s] at hu
      linarith)).1

/-- The traces from the lowest family to the family, through the vertex. -/
def throughVertex :
    ConeFamily B.obj.obj v (𝟙 _) (familyOf B) (familyOf (bottomFamily B C)) where
  weight _ _ u _ := stepDown (-C - 3) u + stepUp (-C - 2) u
  contDiff_weight _ _ := contDiff_heightWeight ((contDiff_step _).1.add (contDiff_step _).2) _
  weight_map _ _ _ _ := rfl
  startMap L κ := simplexMap κ
  stopMap L κ := simplexMap κ
  cylinder_start L κ := (objAt_levelFamily B _ κ).1.symm
  cylinder_stop L κ := congrArg CobObj.cylinder (objAt_familyOf B κ).symm
  time_lt L κ s := by
    rw [(objAt_levelFamily B _ κ).2 s]
    linarith [(time_bounds B hC κ s).1]
  pinnedBelow L κ := isPinnedBelow_conePath_one (δ := 1 / 3) (by norm_num) fun s u hu => by
    rw [(objAt_levelFamily B _ κ).2 s] at hu
    rw [(step_of_le (t := -C - 3) (u := u) (by linarith)).1,
      (step_of_le (t := -C - 2) (u := u) (by linarith)).2, add_zero]
  pinnedAbove L κ := isPinnedAbove_conePath_one (δ := 1 / 3) (by norm_num) fun s u hu => by
    have := (time_bounds B hC κ s).1
    rw [(step_of_ge (t := -C - 3) (u := u) (by linarith)).1,
      (step_of_ge (t := -C - 2) (u := u) (by linarith)).2, zero_add]

/-- The traces from the vertex below up to the family and on to the vertex above. -/
def acrossFamily :
    ConeFamily B.obj.obj v (𝟙 _) (familyOf (upperFamily B v C))
      (familyOf (lowerFamily B v C)) where
  weight _ _ u _ := stepUp (-C - 2) u - stepUp C u
  contDiff_weight _ _ := contDiff_heightWeight ((contDiff_step _).2.sub (contDiff_step _).2) _
  weight_map _ _ _ _ := rfl
  startMap L _ := fun _ => v
  stopMap L _ := fun _ => v
  cylinder_start L κ := (objAt_vertexFamily B v _ κ).1.symm
  cylinder_stop L κ := (objAt_vertexFamily B v _ κ).1.symm
  time_lt L κ s := by
    rw [(objAt_vertexFamily B v _ κ).2 s, (objAt_vertexFamily B v _ κ).2 s]
    linarith [(time_bounds B hC κ s).1, (time_bounds B hC κ s).2]
  pinnedBelow L κ := isPinnedBelow_conePath_zero (δ := 1 / 3) (by norm_num) fun s u hu => by
    rw [(objAt_vertexFamily B v _ κ).2 s] at hu
    rw [(step_of_le (t := -C - 2) (u := u) (by linarith)).2,
      (step_of_le (t := C) (u := u)
        (by linarith [(time_bounds B hC κ s).1, (time_bounds B hC κ s).2])).2, sub_zero]
  pinnedAbove L κ := isPinnedAbove_conePath_zero (δ := 1 / 3) (by norm_num) fun s u hu => by
    rw [(objAt_vertexFamily B v _ κ).2 s] at hu
    rw [(step_of_ge (t := C) (u := u) (by linarith)).2,
      (step_of_ge (t := -C - 2) (u := u)
        (by linarith [(time_bounds B hC κ s).1, (time_bounds B hC κ s).2])).2, sub_self]

/-- The homotopy from straight cylinders to the traces through the vertex. -/
def throughHomotopy :
    ConeFamily B.obj.obj v (fst Δ[n] Δ[1]) (fst Δ[n] Δ[1] ≫ familyOf B)
      (fst Δ[n] Δ[1] ≫ familyOf (bottomFamily B C)) where
  weight L κ u e := (1 - LongCuts.time (vertexValues κ.2) e) +
    LongCuts.time (vertexValues κ.2) e * (stepDown (-C - 3) u + stepUp (-C - 2) u)
  contDiff_weight L κ :=
    (contDiff_const.sub ((TimeBounded.contDiff_time _).comp contDiff_snd)).add
      (((TimeBounded.contDiff_time _).comp contDiff_snd).mul
        (contDiff_heightWeight ((contDiff_step _).1.add (contDiff_step _).2) _))
  weight_map {L L'} f κ u s := by
    have e : LongCuts.time (vertexValues κ.2) (ExtSimplex.map f.unop.toOrderHom s).1 =
        LongCuts.time (vertexValues ((Δ[1] : SSet.{0}).map f κ.2)) s.1 :=
      TimeBounded.weight_map _ _ _
    simp only [e]
    rfl
  startMap L κ := simplexMap κ.1
  stopMap L κ := simplexMap κ.1
  cylinder_start L κ := (objAt_levelFamily B _ κ.1).1.symm
  cylinder_stop L κ := congrArg CobObj.cylinder (objAt_familyOf B κ.1).symm
  time_lt L κ s := (throughVertex B v hC).time_lt L κ.1 s
  pinnedBelow L κ := isPinnedBelow_conePath_one (δ := 1 / 3) (by norm_num) fun s u hu => by
    have hu' : u < -C - 3 + 1 / 3 :=
      (objAt_levelFamily B (-C - 3) κ.1).2 s ▸ hu
    rw [(step_of_le (t := -C - 3) (u := u) (by linarith)).1,
      (step_of_le (t := -C - 2) (u := u) (by linarith)).2]
    ring
  pinnedAbove L κ := isPinnedAbove_conePath_one (δ := 1 / 3) (by norm_num) fun s u hu => by
    have hu' : (objAt (familyOf B) κ.1).time s - 1 / 3 < u := hu
    have := (time_bounds B hC κ.1 s).1
    rw [(step_of_ge (t := -C - 3) (u := u) (by linarith)).1,
      (step_of_ge (t := -C - 2) (u := u) (by linarith)).2]
    ring

include v hC in
/-- The family and the same manifolds at the lowest time. -/
theorem isStraightPair_bottom :
    IsStraightPair (familyOf B) (familyOf (bottomFamily B C)) where
  cylinder_eq _L κ :=
    (objAt_levelFamily B _ κ).1.trans
      (congrArg CobObj.cylinder (objAt_familyOf B κ).symm)
  time_lt := (throughVertex B v hC).time_lt

include hZ hC in
/-- The traces through the vertex act by an isomorphism in homology. -/
theorem isHomologyIso_throughVertex (hT : IsIncreasing T) (hT' : IsDiverging T) (k : Type)
    [CommRing k] :
    IsHomologyIso k (precompose (T.liftsUniquely_forget hZ) (throughVertex B v hC).edge
      (throughVertex B v hC).edge_tgt (throughVertex B v hC).edge_src) := by
  have h := isStraightPair_bottom B (v := v) hC
  obtain ⟨N, hN⟩ := hT' (C + 1 + 1)
  let D := throughHomotopy B v hC
  let Φ := precompose (T.liftsUniquely_forget hZ) D.edge D.edge_tgt D.edge_src
  have key : ∀ (c : Δ[n] ⟶ Δ[n] ⊗ Δ[1]) (hc : c ≫ fst Δ[n] Δ[1] = 𝟙 _)
      (η : Δ[n] ⟶ (boundedNerve F E d).obj (op ⦋1⦌))
      (h₀ : η ≫ (boundedNerve F E d).map (SimplexCategory.δ 0).op = familyOf B)
      (h₁ : η ≫ (boundedNerve F E d).map (SimplexCategory.δ 1).op =
        familyOf (bottomFamily B C)),
      c ≫ D.edge = η →
      reindex (a := fst Δ[n] Δ[1] ≫ familyOf B) c (by rw [reassoc_of% hc])
          ((T.forget hZ).app (op ⦋0⦌)) ≫ Φ ≫
          reindex (fst Δ[n] Δ[1]) rfl ((T.forget hZ).app (op ⦋0⦌)) =
        precompose (T.liftsUniquely_forget hZ) η h₀ h₁ := by
    intro c hc η h₀ h₁ e
    rw [← Category.assoc, reindex_precompose (T.liftsUniquely_forget hZ) D.edge D.edge_tgt
      D.edge_src c e h₀ h₁ (by rw [reassoc_of% hc]) (by rw [reassoc_of% hc]), Category.assoc]
    refine (congrArg (precompose (T.liftsUniquely_forget hZ) η h₀ h₁ ≫ ·) ?_).trans
      (Category.comp_id _)
    ext L z
    refine Subtype.ext (Prod.ext rfl ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hc L) z.1.2
  refine IsHomologyIso.of_homotopy (prismHomotopy (familyOf B) (familyOf (bottomFamily B C)) Φ
    (key SSet.ι₀ (by ext L z; rfl) (straightEdge h) (straightEdge_tgt h) (straightEdge_src h) ?_)
    (key SSet.ι₁ (by ext L z; rfl) (throughVertex B v hC).edge (throughVertex B v hC).edge_tgt
      (throughVertex B v hC).edge_src ?_))
    (isHomologyIso_straight hZ h (R := C + 1)
      (fun L κ s => by linarith [(time_bounds B hC κ s).2]) hN hT k)
  all_goals
    refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun κ => ?_)
    refine chain_ext (F := F) (E := E) (d := d) (l := L.unop.len) rfl rfl ?_
  · refine Eq.trans ?_ (chainGraph_straightEdge h κ).symm
    refine congrArg some (D.graph_bordism_eq (SSet.ι₀.app L κ) (f := simplexMap κ)
      (fun u s => conePath_of_one ?_) (congrArg CobObj.cylinder (objAt_familyOf B κ).symm))
    change (1 - LongCuts.time _ s.1) + _ = 1
    rw [show LongCuts.time (vertexValues (SSet.ι₀.app L κ : (Δ[n] ⊗ Δ[1]).obj L).2) s.1 = 0 from
      (congrArg (fun c => TimeBounded.weight c s) (funext fun _ => Nat.cast_zero)).trans
        (TimeBounded.weight_zero s)]
    ring
  · refine congrArg some (Set.ext fun z => and_congr ?_ Iff.rfl)
    have hw : ∀ u, D.weight L (SSet.ι₁.app L κ) u (graphParam z).1 =
        (throughVertex B v hC).weight L κ u (graphParam z).1 := fun u => by
      change (1 - LongCuts.time _ _) + LongCuts.time _ _ * _ = _
      rw [show LongCuts.time (vertexValues (SSet.ι₁.app L κ : (Δ[n] ⊗ Δ[1]).obj L).2)
          (graphParam z).1 = 1 from
        (congrArg (fun c => TimeBounded.weight c _) (funext fun _ => Nat.cast_one)).trans
          (TimeBounded.weight_one _)]
      change _ = stepDown (-C - 3) u + stepUp (-C - 2) u
      ring
    have hpt : ∀ u, conePath v (simplexMap κ) (D.weight L (SSet.ι₁.app L κ)) u (graphParam z).1 =
        conePath v (simplexMap κ) ((throughVertex B v hC).weight L κ) u (graphParam z).1 :=
      fun u => by simp only [conePath, hw]
    exact mem_traceGraph_congr (isPath_conePath v _ (D.contDiff_weight L _))
      (isPath_conePath v _ ((throughVertex B v hC).contDiff_weight L κ)) B.obj.obj rfl rfl rfl rfl
      (hpt _) (congrArg (fun g => deriv g _) (funext hpt))

/-- The vertex, as a map from the point. -/
abbrev vertexPoint : (Δ[0] : SSet.{0}) ⟶ Δ[n] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)

/-- The simplices of the vertex are constant. -/
theorem simplexMap_vertexPoint {L : SimplexCategoryᵒᵖ} (κ : (Δ[0] : SSet.{0}).obj L) :
    simplexMap ((vertexPoint v).app L κ) = fun _ => v :=
  rfl

/-- Over the vertex a family of traces with the constant maps at the ends is straight. -/
theorem graph_edge_vertex {b b' : Δ[n] ⟶ (boundedNerve F E d).obj (op ⦋0⦌)}
    (D : ConeFamily B.obj.obj v (𝟙 _) b b') {L : SimplexCategoryᵒᵖ} (κ : (Δ[0] : SSet.{0}).obj L)
    (hb : D.stopMap L ((vertexPoint v).app L κ) = fun _ => v) :
    chainGraph ((vertexPoint v ≫ D.edge).app L κ : BoundedChain F E d 1 L.unop.len) =
      some ((objAt (vertexPoint v ≫ b) κ).cylinder ∩
        {z | (objAt (vertexPoint v ≫ b') κ).time (graphParam z) ≤ graphTime z ∧
          graphTime z ≤ (objAt (vertexPoint v ≫ b) κ).time (graphParam z)}) := by
  refine congrArg some (D.graph_bordism_eq ((vertexPoint v).app L κ) (f := fun _ => v)
    (fun u s => ?_) (hb ▸ D.cylinder_stop L _))
  simp only [conePath, simplexMap_vertexPoint, NatTrans.id_app, types_id_apply]
  rw [← add_smul, sub_add_cancel, one_smul]

include hZ in
/-- Precomposition by traces over the vertex that are straight there is an isomorphism in
homology. -/
theorem isHomologyIso_vertexEdge {b b' : Δ[n] ⟶ (boundedNerve F E d).obj (op ⦋0⦌)}
    (D : ConeFamily B.obj.obj v (𝟙 _) b b')
    (hb : ∀ L κ, D.stopMap L ((vertexPoint v).app L κ) = fun _ => v)
    (hb' : ∀ L κ, D.startMap L ((vertexPoint v).app L κ) = fun _ => v)
    (hR : ∀ (L : SimplexCategoryᵒᵖ) (κ : (Δ[0] : SSet.{0}).obj L) s,
      (objAt (vertexPoint v ≫ b) κ).time s < C + 2)
    (hT : IsIncreasing T) (hT' : IsDiverging T) (k : Type) [CommRing k] :
    IsHomologyIso k (precompose (T.liftsUniquely_forget hZ) (vertexPoint v ≫ D.edge)
      (a := vertexPoint v ≫ b) (a' := vertexPoint v ≫ b')
      (by rw [Category.assoc, D.edge_tgt]) (by rw [Category.assoc, D.edge_src])) :=
  isHomologyIso_of_straightGraph hZ _ _ _
    ⟨fun L κ => ((D.cylinder_start L _).symm.trans
      ((congrArg (fun g => (B.obj.obj.pullback g).cylinder) ((hb' L κ).trans (hb L κ).symm)).trans
        (D.cylinder_stop L _)) :), fun L _κ s => D.time_lt L _ s⟩
    hR hT hT' k fun L κ => graph_edge_vertex B v D κ (hb L κ)

/-- A constant family at the vertex is constant along the simplex. -/
theorem familyOf_vertex (t : ℝ) :
    SSet.stdSimplex.isTerminalObj₀.from _ ≫ vertexPoint v ≫
        familyOf (constantFamily B.obj.obj (fun _ : Fin (n + 1) => v) t) =
      familyOf (constantFamily B.obj.obj (fun _ : Fin (n + 1) => v) t) := by
  refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun κ => ?_)
  refine ComposableArrows.ext₀ (boundedObj_ext ?_)
  refine CobObj.ext (funext fun s => ?_) ?_
  · exact ((objAt_vertexFamily B v t _).2 s).trans
      ((objAt_vertexFamily B v t κ).2 s).symm
  · exact (objAt_vertexFamily B v t _).1.trans
      (objAt_vertexFamily B v t κ).1.symm

end

include hZ in
/-- **The fibre over a vertex includes by an isomorphism in homology.** -/
theorem isHomologyIso_vertex (hT : IsIncreasing T) (hT' : IsDiverging T) (k : Type) [Field k]
    (n : ℕ) (σ : Δ[n] ⟶ (boundedNerve F E d).obj (op ⦋0⦌)) (v : Fin (n + 1)) :
    IsHomologyIso k (reindex (a := σ)
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) : Δ[0] ⟶ Δ[n]) rfl
      ((T.forget hZ).app (op ⦋0⦌))) := by
  obtain ⟨B, rfl⟩ := exists_familyOf_eq σ
  obtain ⟨C, hC⟩ := B.property
  let hα := T.liftsUniquely_forget hZ
  let V₁ := familyOf (lowerFamily B v C)
  let V₃ := familyOf (upperFamily B v C)
  let P := precompose hα (upFromVertex B v hC).edge (upFromVertex B v hC).edge_tgt
    (upFromVertex B v hC).edge_src
  -- the composite through the vertex
  have hPQ : IsHomologyIso k (P ≫ precompose hα (downToVertex B v).edge
      (downToVertex B v).edge_tgt (downToVertex B v).edge_src) := by
    rw [(upFromVertex B v hC).precompose_comp hZ (downToVertex B v) (throughVertex B v hC)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun L κ s u hu => ?_)
      (fun L κ s u hu => ?_)]
    · exact isHomologyIso_throughVertex hZ B v hC hT hT' k
    · rw [(objAt_vertexFamily B v _ κ).2 s] at hu
      filter_upwards [Iio_mem_nhds (show u < -C - 2 + 1 / 3 by linarith)] with w hw
      simp only [mem_Iio] at hw
      change stepDown _ w + stepUp _ w = stepDown _ w
      rw [(step_of_le (t := -C - 2) (u := w) (by linarith)).2, add_zero]
    · rw [(objAt_vertexFamily B v _ κ).2 s] at hu
      filter_upwards [Ioi_mem_nhds (show -C - 2 - 1 / 3 < u by linarith)] with w hw
      simp only [mem_Ioi] at hw
      change stepDown _ w + stepUp _ w = stepUp _ w
      rw [(step_of_ge (t := -C - 3) (u := w) (by linarith)).1, zero_add]
  -- the inclusions of the constant families
  have hV₁ : IsHomologyIso k (reindex (a := V₁) (vertexPoint v) rfl
      ((T.forget hZ).app (op ⦋0⦌))) :=
    isHomologyIso_reindex_constant _ _ _ (familyOf_vertex B v _)
  have hV₃ : IsHomologyIso k (reindex (a := V₃) (vertexPoint v) rfl
      ((T.forget hZ).app (op ⦋0⦌))) :=
    isHomologyIso_reindex_constant _ _ _ (familyOf_vertex B v _)
  have hCpos : 0 ≤ C := (abs_nonneg _).trans (hC (ExtSimplex.vertex v))
  -- the composite across the family
  have hGP : IsHomologyIso k (precompose hα (downAbove B v hC).edge
      (downAbove B v hC).edge_tgt (downAbove B v hC).edge_src ≫ P) := by
    rw [(downAbove B v hC).precompose_comp hZ (upFromVertex B v hC) (acrossFamily B v hC)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun L κ s u hu => ?_)
      (fun L κ s u hu => ?_)]
    · refine hV₃.of_comp_left ?_
      rw [reindex_precompose hα (acrossFamily B v hC).edge (acrossFamily B v hC).edge_tgt
        (acrossFamily B v hC).edge_src (vertexPoint v) rfl
        (b := vertexPoint v ≫ V₃) (b' := vertexPoint v ≫ V₁)
        (by rw [Category.assoc, (acrossFamily B v hC).edge_tgt])
        (by rw [Category.assoc, (acrossFamily B v hC).edge_src]) rfl rfl]
      refine IsHomologyIso.comp (isHomologyIso_vertexEdge hZ B v (C := C) (acrossFamily B v hC)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun L κ s => ?_) hT hT' k) hV₁
      exact ((objAt_vertexFamily B v _ ((vertexPoint v).app L κ)).2 s).trans_lt
        (by linarith)
    · have := (time_bounds B hC κ s).2
      filter_upwards [Iio_mem_nhds (show u < C + 1 / 3 by linarith)] with w hw
      simp only [mem_Iio] at hw
      change stepUp _ w - stepUp _ w = stepUp _ w
      rw [(step_of_le (t := C) (u := w) (by linarith)).2, sub_zero]
    · have := (time_bounds B hC κ s).1
      filter_upwards [Ioi_mem_nhds (show -C - 1 / 3 < u by linarith)] with w hw
      simp only [mem_Ioi] at hw
      change stepUp _ w - stepUp _ w = stepDown _ w
      rw [(step_of_ge (t := -C - 2) (u := w) (by linarith)).2]
      rfl
  have hP : IsHomologyIso k P := IsHomologyIso.of_comp_comp hGP hPQ
  refine hP.of_comp_right ?_
  rw [reindex_precompose hα (upFromVertex B v hC).edge (upFromVertex B v hC).edge_tgt
    (upFromVertex B v hC).edge_src (vertexPoint v) rfl
    (b := vertexPoint v ≫ familyOf B) (b' := vertexPoint v ≫ V₁)
    (by rw [Category.assoc, (upFromVertex B v hC).edge_tgt])
    (by rw [Category.assoc, (upFromVertex B v hC).edge_src]) rfl rfl]
  refine IsHomologyIso.comp (isHomologyIso_vertexEdge hZ B v (C := C) (upFromVertex B v hC)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun L κ s => ?_) hT hT' k) hV₁
  exact lt_of_le_of_lt (time_bounds B hC ((vertexPoint v).app L κ) s).2 (by linarith)

end StableMappingClass.Trace
