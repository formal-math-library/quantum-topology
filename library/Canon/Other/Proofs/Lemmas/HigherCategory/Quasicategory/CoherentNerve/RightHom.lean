import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.Ulift
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.CubeSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.PathChains
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceFactor

/-!
# The space of maps in a coherent nerve

The simplices of the slice over a vertex of a coherent nerve which forget to one vertex are the
maps of the chains of paths into the space of maps between the two objects, by their values on the
paths to the last vertex. So that space maps to the fibre of the slice by a weak equivalence.

## Main definitions

* `Canon.coherentNerve.fibre`
* `Canon.coherentNerve.fibreIso`

## Main results

* `Canon.coherentNerve.isWeakEquivalence_fibreUnit`
* `Canon.coherentNerve.mem_landing_iff`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CategoryTheory.SimplicialNerve.HornFilling (pt mkChain le_of_chain le_of_mem chain_mono
  app_heq_of_eq app_heq_of_chain)

universe u

namespace Canon.coherentNerve

variable {C : Type u} [EnrichedCategory SSet.{0} C] {m m' L L' : SimplexCategoryᵒᵖ}

/-- A map as one between equal objects. -/
def castHom {A A' B B' : C} (eA : A = A') (eB : B = B') (f : (A ⟶[SSet.{0}] B).obj L) :
    (A' ⟶[SSet.{0}] B').obj L :=
  eA ▸ eB ▸ f

theorem castHom_heq {A A' B B' : C} (eA : A = A') (eB : B = B')
    (f : (A ⟶[SSet.{0}] B).obj L) : castHom eA eB f ≍ f := by
  subst eA eB
  rfl

theorem map_castHom {A A' B B' : C} (eA : A = A') (eB : B = B') (u : L ⟶ L')
    (f : (A ⟶[SSet.{0}] B).obj L) :
    (A' ⟶[SSet.{0}] B').map u (castHom eA eB f) = castHom eA eB ((A ⟶[SSet.{0}] B).map u f) := by
  subst eA eB
  rfl

theorem eId_heq {A A' : C} (e : A = A') :
    (eId SSet.{0} A).app L PUnit.unit ≍ (eId SSet.{0} A').app L PUnit.unit := by
  subst e
  rfl

/-- Composing with the identity of an equal object changes nothing. -/
theorem compAt_eId_heq {A B E A₀ : C} (eA : A = A₀) (eB : B = A₀)
    {f : (A ⟶[SSet.{0}] B).obj L} (hf : f ≍ (eId SSet.{0} A₀).app L PUnit.unit)
    (g : (B ⟶[SSet.{0}] E).obj L) : compAt f g ≍ g := by
  subst eA eB
  obtain rfl := eq_of_heq hf
  exact heq_of_eq (coherentTriangle.eId_comp_apply g)

variable {v w : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)}

/-- The simplices of the slice over a vertex which forget to the simplices of a second vertex. -/
def fibre (v w : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)) :
    (SSet.overVertex v).Subcomplex where
  obj m := {σ | (SSet.overVertex.forget v).app m σ =
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
      (SimplexCategory.const m.unop ⦋0⦌ 0).op w}
  map g σ hσ := by
    refine (NatTrans.naturality_apply (SSet.overVertex.forget v) g σ).trans ?_
    rw [hσ, ← Functor.map_comp_apply]
    rfl

section Value

variable {σ : (SSet.overVertex v).obj m} (hσ : σ ∈ (fibre v w).obj m)

include hσ

/-- The objects of a simplex of the fibre other than the last are that of the second vertex. -/
theorem fibre_obj (a : Fin (m.unop.len + 1)) : objAt σ.1 (pt.{0} a.castSucc) = point w :=
  congrArg (fun s ↦ objAt s (pt.{0} a)) hσ

/-- A simplex of the fibre assigns identities to the paths avoiding the last vertex. -/
theorem app_heq_eId {a b : Fin (m.unop.len + 1)}
    (p : (nerve (pt.{0} a.castSucc ⟶ pt.{0} b.castSucc)).obj L) :
    (σ.1.map (pt.{0} a.castSucc) (pt.{0} b.castSucc)).app L p ≍
      (eId SSet.{0} (point w)).app L PUnit.unit := by
  let q : (nerve (pt.{0} a ⟶ pt.{0} b)).obj L := mkChain (fun k ↦
    { I := {c | (⟨c.down.castSucc⟩ : ULift.{0} _) ∈ (p.obj k).I}
      left := (p.obj k).left
      right := (p.obj k).right
      left_le := fun c hc ↦ ULift.down_le.1 (Fin.castSucc_le_castSucc_iff.1 (le_of_mem p hc).1)
      le_right := fun c hc ↦ ULift.down_le.1
        (Fin.castSucc_le_castSucc_iff.1 (le_of_mem p hc).2) })
    fun _ _ h _ hc ↦ chain_mono p h hc
  let F := SimplicialThickening.functor
    (SSet.overVertex.initialFace m.unop).toOrderHom.uliftMap
  refine HEq.trans ?_ ((app_heq_of_eq hσ q).trans ?_)
  · refine app_heq_of_chain σ.1 (q := (F.map (pt a) (pt b)).app L q) rfl rfl
      fun k ↦ Set.ext fun c ↦ ⟨fun hc ↦ ?_, ?_⟩
    · obtain ⟨c', e⟩ := Fin.exists_castSucc_eq.2
        ((le_of_mem p hc).2.trans_lt (Fin.castSucc_lt_last b)).ne
      obtain rfl : (⟨c'.castSucc⟩ : ULift.{0} _) = c := ULift.ext _ _ e
      exact ⟨⟨c'⟩, hc, rfl⟩
    · rintro ⟨c', hc', rfl⟩
      exact hc'
  · exact heq_of_eq (map_self_eq_eId w ⟨⟨0⟩⟩ L _)

/-- A simplex of the fibre forgets the part of a composite of paths before the last vertex. -/
theorem app_concat_heq {a b : Fin (m.unop.len + 1)} {c : Fin (m.unop.len + 1 + 1)}
    (p : (nerve (pt.{0} a.castSucc ⟶ pt.{0} b.castSucc)).obj L)
    (q : (nerve (pt.{0} b.castSucc ⟶ pt.{0} c)).obj L) :
    (σ.1.map (pt.{0} a.castSucc) (pt.{0} c)).app L (SimplicialNerve.HornFilling.concat p q) ≍
      (σ.1.map (pt.{0} b.castSucc) (pt.{0} c)).app L q :=
  (heq_of_eq (congr_arg (fun F ↦ F.app L (p, q))
    (σ.1.map_comp (pt.{0} a.castSucc) (pt.{0} b.castSucc) (pt.{0} c)))).trans
    (compAt_eId_heq (fibre_obj hσ a) (fibre_obj hσ b) (app_heq_eId hσ p) _)

/-- The value of a simplex of the fibre on a chain. -/
def chainValue (T : Chain.{u} m.unop L) : (point w ⟶[SSet.{0}] point v).obj L :=
  castHom (fibre_obj hσ _) (point_eq σ (pt.{0} (Fin.last _)) rfl).symm
    ((σ.1.map (pt.{0} (T.top 0).castSucc) (pt.{0} (Fin.last _))).app L (pathOf T))

/-- A simplex of the fibre takes on paths to the last vertex its values on their chains. -/
theorem app_heq_chainValue {a : Fin (m.unop.len + 1)}
    (p : (nerve (pt.{0} a.castSucc ⟶ pt.{0} (Fin.last (m.unop.len + 1)))).obj L) :
    (σ.1.map (pt.{0} a.castSucc) (pt.{0} (Fin.last _))).app L p ≍
      chainValue hσ (chainOf p) := by
  let T := chainOf.{u} p
  have hmem : ∀ k, ∀ c ∈ pathSets p k, (⟨c.castSucc⟩ : ULift.{0} _) ∈ (p.obj k).I := fun k c hc ↦ by
    rcases mem_pathSets.1 hc with rfl | h
    · rw [Fin.lastCases_castSucc]
      exact (p.obj k).left
    · exact h
  have htop : ∀ k, (⟨(T.top 0).castSucc⟩ : ULift.{0} _) ∈ (p.obj k).I := fun k ↦
    chain_mono p (Fin.zero_le k) (hmem 0 _ (Finset.mem_filter.1 (T.top_mem 0)).1)
  let P := SimplicialNerve.HornFilling.segment p a.castSucc (T.top 0).castSucc
    (le_of_mem p (htop 0)).1 (SimplicialNerve.HornFilling.contains_left p) htop
  refine HEq.trans (app_heq_of_chain σ.1 (q := SimplicialNerve.HornFilling.concat P (pathOf T))
    rfl rfl fun k ↦ Set.ext fun c ↦ ⟨fun hc ↦ ?_, ?_⟩)
    ((app_concat_heq hσ P (pathOf T)).trans (castHom_heq _ _ _).symm)
  · by_cases hc' : c.down ≤ (T.top 0).castSucc
    · exact Or.inl ⟨hc, (le_of_mem p hc).1, hc'⟩
    · refine Or.inr ?_
      by_cases hl : c.down = Fin.last _
      · exact Or.inl hl
      · obtain ⟨b, e⟩ := Fin.exists_castSucc_eq.2 hl
        refine Or.inr ⟨b, Finset.mem_filter.2 ⟨mem_pathSets.2 (Or.inr (e ▸ hc)), ?_⟩, e⟩
        exact (Chain.top_ofSets _ _ _ 0).ge.trans
          (Fin.castSucc_le_castSucc_iff.1 (e ▸ le_of_not_ge hc'))
  · rintro (h | h | ⟨b, hb, e⟩)
    · exact h.1
    · exact (ULift.ext _ _ h : c = ⟨Fin.last _⟩) ▸ (p.obj k).right
    · exact (ULift.ext _ _ e : (⟨b.castSucc⟩ : ULift.{0} _) = c) ▸
        hmem k b (Finset.mem_filter.1 hb).1

/-- The values on chains are natural. -/
theorem map_chainValue (g : L ⟶ L') (T : Chain.{u} m.unop L) :
    (point w ⟶[SSet.{0}] point v).map g (chainValue hσ T) = chainValue hσ (T.restrict g) := by
  unfold chainValue
  refine (map_castHom _ _ g _).trans (eq_of_heq ((castHom_heq _ _ _).trans ?_))
  refine (heq_of_eq (NatTrans.naturality_apply
    (σ.1.map (pt.{0} (T.top 0).castSucc) (pt.{0} (Fin.last _))) g (pathOf T)).symm).trans ?_
  refine (app_heq_chainValue hσ _).trans (heq_of_eq (congrArg (chainValue hσ) ?_))
  exact (chainOf_map g (pathOf T)).trans (by rw [chainOf_pathOf])

end Value

/-- The values of a restricted simplex of the fibre. -/
theorem chainValue_map {σ : (SSet.overVertex v).obj m} (hσ : σ ∈ (fibre v w).obj m) (g : m ⟶ m')
    (T : Chain.{u} m'.unop L) :
    chainValue ((fibre v w).map g hσ) T = chainValue hσ (T.image g.unop) := by
  refine eq_of_heq (((castHom_heq _ _ _).trans ?_).trans (castHom_heq _ _ _).symm)
  let F := SimplicialThickening.functor (SSet.overVertex.extendLast g.unop).toOrderHom.uliftMap
  show (σ.1.map (F.obj (pt (T.top 0).castSucc)) (F.obj (pt (Fin.last _)))).app L
    ((F.map (pt (T.top 0).castSucc) (pt (Fin.last _))).app L (pathOf T)) ≍ _
  refine app_heq_of_chain σ.1 ((SSet.overVertex.extendLast_castSucc g.unop _).trans
    (congrArg Fin.castSucc (T.top_image g.unop 0).symm))
    (SSet.overVertex.extendLast_last g.unop) fun k ↦ Set.ext fun c ↦ ⟨?_, ?_⟩
  · rintro ⟨b, hb | ⟨b', hb', e⟩, rfl⟩
    · refine Or.inl ?_
      show (SSet.overVertex.extendLast g.unop).toOrderHom b.down = _
      rw [hb]
      exact SSet.overVertex.extendLast_last g.unop
    · refine Or.inr ⟨g.unop.toOrderHom b', Finset.mem_image_of_mem _ hb', ?_⟩
      show _ = (SSet.overVertex.extendLast g.unop).toOrderHom b.down
      rw [← e]
      exact (SSet.overVertex.extendLast_castSucc g.unop b').symm
  · rintro (hc | ⟨b, hb, e⟩)
    · exact ⟨⟨Fin.last _⟩, Or.inl rfl,
        ULift.ext _ _ ((SSet.overVertex.extendLast_last g.unop).trans hc.symm)⟩
    · obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
      exact ⟨⟨b'.castSucc⟩, Or.inr ⟨b', hb', rfl⟩,
        ULift.ext _ _ ((SSet.overVertex.extendLast_castSucc g.unop b').trans e)⟩

/-- The map of chains of a simplex of the fibre. -/
def valueMap (σ : (fibre v w : SSet.{u}).obj m) :
    cube.obj m.unop ⟶ SSet.uliftFunctor.{u, 0}.obj (point w ⟶[SSet.{0}] point v) where
  app l := ↾fun (T : Chain.{u} m.unop l) ↦ ULift.up.{u} (chainValue σ.2 T)
  naturality _ _ g := by
    refine ConcreteCategory.hom_ext _ _ fun T ↦ ?_
    exact congrArg ULift.up (map_chainValue σ.2 g T).symm

/-- The maps of chains of the simplices of the fibre. -/
def toCube : (fibre v w : SSet.{u}) ⟶
    cubeSpace (SSet.uliftFunctor.{u, 0}.obj (point w ⟶[SSet.{0}] point v)) where
  app m := ↾fun σ ↦ valueMap σ
  naturality m m' g := by
    refine ConcreteCategory.hom_ext _ _ fun σ ↦ SSet.hom_ext fun l ↦ ?_
    refine ConcreteCategory.hom_ext _ _ fun T ↦ ?_
    exact congrArg ULift.up (chainValue_map σ.2 g T)

/-- Which end a vertex of the cone is on. -/
def endOf {n : ℕ} (i : Fin (n + 1)) : Fin 2 :=
  if i = Fin.last n then 1 else 0

theorem endOf_mono {n : ℕ} : Monotone (endOf (n := n)) := fun i j h ↦ by
  dsimp only [endOf]
  split_ifs with hi hj
  · exact le_rfl
  · exact absurd (le_antisymm (Fin.le_last j) (hi ▸ h)) hj
  · exact Fin.zero_le _
  · exact le_rfl

theorem endOf_castSucc {n : ℕ} (i : Fin (n + 1)) : endOf i.castSucc = 0 :=
  if_neg (Fin.castSucc_lt_last i).ne

theorem endOf_last (n : ℕ) : endOf (Fin.last n) = 1 :=
  if_pos rfl

theorem endsHom_heq_of_eq {A B : C} {f : (A ⟶[SSet.{0}] B).obj L} {a b : Fin 2} (ha : a = 0)
    (hb : b = 1) (h : a ≤ b) : coherentTriangle.endsHom f a b h ≍ f := by
  subst ha hb
  rfl

theorem endsHom_heq_eId {A B : C} (f : (A ⟶[SSet.{0}] B).obj L) {a b : Fin 2} (ha : a = 0)
    (hb : b = 0) (h : a ≤ b) :
    coherentTriangle.endsHom f a b h ≍ (eId SSet.{0} A).app L PUnit.unit := by
  subst ha hb
  rfl

/-- Composites of maps between the ends. -/
theorem endsHom_comp {A B : C} {f f' f'' : (A ⟶[SSet.{0}] B).obj L} {a b c : Fin 2} (hab : a ≤ b)
    (hbc : b ≤ c) (h₀ : b = 0 → c = 1 → f'' = f') (h₁ : b = 1 → f'' = f) :
    coherentTriangle.endsHom f'' a c (hab.trans hbc) =
      compAt (coherentTriangle.endsHom f a b hab) (coherentTriangle.endsHom f' b c hbc) := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact (coherentTriangle.eId_comp_apply _).symm
  · exact (h₀ rfl rfl).trans (coherentTriangle.eId_comp_apply _).symm
  · exact absurd hbc (show ¬ (1 : Fin 2) ≤ 0 by decide)
  · exact (h₁ rfl).trans (coherentTriangle.comp_eId_apply _).symm
  · exact absurd hab (show ¬ (1 : Fin 2) ≤ 0 by decide)
  · exact absurd hab (show ¬ (1 : Fin 2) ≤ 0 by decide)
  · exact absurd hbc (show ¬ (1 : Fin 2) ≤ 0 by decide)
  · exact (coherentTriangle.eId_comp_apply _).symm

/-- The simplex of the coherent nerve given by a map of chains. -/
noncomputable def ofCube (h : cube.obj m.unop ⟶
      SSet.uliftFunctor.{u, 0}.obj (point w ⟶[SSet.{0}] point v)) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋m.unop.len + 1⦌) where
  obj x := ForgetEnrichment.of SSet.{0}
    (coherentTriangle.ends (point w) (point v) (endOf x.as.down))
  map x y :=
    { app := fun L ↦ ↾fun p ↦ coherentTriangle.endsHom
        (ULift.down (h.app L (chainOf (a := x.as.down) (b := y.as.down) p)))
        (endOf x.as.down) (endOf y.as.down)
        (endOf_mono (le_of_chain (x := x.as.down) (y := y.as.down) p))
      naturality := fun L L' g ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
        refine Eq.trans ?_ (coherentTriangle.endsHom_map g _ _ _ _).symm
        refine congrArg (fun f ↦ coherentTriangle.endsHom f _ _ _) ?_
        refine (congrArg (fun T ↦ ULift.down (h.app L' T)) (chainOf_map g p)).trans ?_
        exact congrArg ULift.down (NatTrans.naturality_apply h g (chainOf p)) }
  map_id x := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    coherentTriangle.endsHom_self _ (endOf x.as.down) _)
  map_comp x y z := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    obtain ⟨⟨a⟩⟩ := x
    obtain ⟨⟨b⟩⟩ := y
    obtain ⟨⟨c⟩⟩ := z
    refine endsHom_comp (endOf_mono (le_of_chain p.1)) (endOf_mono (le_of_chain p.2))
      (fun hb _ ↦ ?_) fun hb ↦ ?_
    · induction b using Fin.lastCases with
      | last => exact absurd (hb.symm.trans (endOf_last _)) (by decide)
      | cast b => exact congrArg (fun T ↦ ULift.down (h.app L T)) (chainOf_concat_castSucc p.1 p.2)
    · induction b using Fin.lastCases with
      | last => exact congrArg (fun T ↦ ULift.down (h.app L T)) (chainOf_concat_last p.1 p.2)
      | cast b => exact absurd ((endOf_castSucc b).symm.trans hb) (by decide))

theorem eqToHom_app_heq {X Y : SSet.{0}} (e : X = Y) (x : X.obj L) :
    (eqToHom e).app L x ≍ x := by
  subst e
  rfl

/-- Simplices of the coherent nerve with equal objects and equal values are equal. -/
theorem simplex_ext {n : ℕ} {σ τ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋n⦌)}
    (ho : ∀ a : Fin (n + 1), σ.obj (pt a) = τ.obj (pt a))
    (hm : ∀ (a b : Fin (n + 1)) L (p : (nerve (pt.{0} a ⟶ pt.{0} b)).obj L),
      (σ.map (pt a) (pt b)).app L p ≍ (τ.map (pt a) (pt b)).app L p) : σ = τ := by
  refine EnrichedFunctor.ext _ (fun x ↦ ho x.as.down) fun x y ↦ ?_
  refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ eq_of_heq ?_)
  exact (eqToHom_app_heq _ _).trans (hm x.as.down y.as.down L p)

/-- The simplex of a map of chains ends at the vertex. -/
theorem ofCube_last (h : cube.obj m.unop ⟶
      SSet.uliftFunctor.{u, 0}.obj (point w ⟶[SSet.{0}] point v)) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
      (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _)).op (ofCube h) = v := by
  refine vertex_ext ?_
  show ForgetEnrichment.of SSet.{0}
    (coherentTriangle.ends (point w) (point v) (endOf (Fin.last _))) = _
  rw [endOf_last]
  rfl

/-- The simplex of a map of chains lies in the fibre. -/
theorem ofCube_mem (h : cube.obj m.unop ⟶
      SSet.uliftFunctor.{u, 0}.obj (point w ⟶[SSet.{0}] point v)) :
    (⟨ofCube h, ofCube_last h⟩ : (SSet.overVertex v).obj m) ∈ (fibre v w).obj m := by
  refine simplex_ext (fun a ↦ ?_) fun a b L p ↦ ?_
  · show ForgetEnrichment.of SSet.{0}
      (coherentTriangle.ends (point w) (point v) (endOf a.castSucc)) = _
    rw [endOf_castSucc]
    rfl
  · refine HEq.trans (b := (eId SSet.{0} (point w)).app L PUnit.unit) ?_
      (heq_of_eq (map_self_eq_eId w ⟨⟨0⟩⟩ L _).symm)
    exact endsHom_heq_eId _ (endOf_castSucc a) (endOf_castSucc b) _

/-- A simplex of the fibre is given by its values on chains. -/
theorem ofCube_valueMap (σ : (fibre v w : SSet.{u}).obj m) : ofCube (valueMap σ) = σ.1.1 := by
  have ho : ∀ a : Fin (m.unop.len + 1 + 1),
      (ofCube (valueMap σ)).obj (pt a) = σ.1.1.obj (pt a) := fun a ↦ by
    show ForgetEnrichment.of SSet.{0} (coherentTriangle.ends _ _ (endOf a)) = _
    induction a using Fin.lastCases with
    | last => rw [endOf_last]; exact congrArg _ (point_eq σ.1 (pt (Fin.last _)) rfl)
    | cast a => rw [endOf_castSucc]; exact congrArg _ (fibre_obj σ.2 a).symm
  refine simplex_ext ho fun a b L p ↦ ?_
  induction b using Fin.lastCases with
  | last =>
    induction a using Fin.lastCases with
    | last =>
      exact ((heq_of_eq (map_self_eq_eId (ofCube (valueMap σ)) ⟨⟨Fin.last _⟩⟩ L p)).trans
        (eId_heq (ho _))).trans (heq_of_eq (map_self_eq_eId σ.1.1 ⟨⟨Fin.last _⟩⟩ L p).symm)
    | cast a =>
      exact (endsHom_heq_of_eq (endOf_castSucc a) (endOf_last _) _).trans
        (app_heq_chainValue σ.2 p).symm
  | cast b =>
    induction a using Fin.lastCases with
    | last => exact absurd (le_of_chain p) (not_le.2 (Fin.castSucc_lt_last b))
    | cast a =>
      exact (endsHom_heq_eId _ (endOf_castSucc a) (endOf_castSucc b) _).trans
        (app_heq_eId σ.2 p).symm

/-- A map of chains gives the values of its simplex. -/
theorem valueMap_ofCube (h : cube.obj m.unop ⟶
      SSet.uliftFunctor.{u, 0}.obj (point w ⟶[SSet.{0}] point v)) :
    valueMap (⟨⟨ofCube h, ofCube_last h⟩, ofCube_mem h⟩ : (fibre v w : SSet.{u}).obj m) = h := by
  refine SSet.hom_ext fun L ↦ ?_
  refine ConcreteCategory.hom_ext _ _ fun T ↦ ?_
  refine ULift.ext _ _ (eq_of_heq ((castHom_heq _ _ _).trans ?_))
  refine (endsHom_heq_of_eq (endOf_castSucc _) (endOf_last _) _).trans (heq_of_eq ?_)
  exact congrArg (fun T ↦ ULift.down (h.app L T)) (chainOf_pathOf T)

/-- The simplices of the fibre are the maps of chains into the space of maps. -/
noncomputable def fibreIso (v w : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)) :
    (fibre v w : SSet.{u}) ≅
      cubeSpace (SSet.uliftFunctor.{u, 0}.obj (point w ⟶[SSet.{0}] point v)) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := valueMap
      invFun := fun h ↦ ⟨⟨ofCube h, ofCube_last h⟩, ofCube_mem h⟩
      left_inv := fun σ ↦ Subtype.ext (Subtype.ext (ofCube_valueMap σ))
      right_inv := valueMap_ofCube })
    fun g ↦ toCube.naturality g

@[simp]
theorem fibreIso_hom : (fibreIso v w).hom = toCube :=
  rfl

/-- A simplex of the fibre lands in a part when its values on chains factor through the part. -/
theorem mem_landing_iff (D : Sub (point v)) {m : SimplexCategoryᵒᵖ}
    (σ : (fibre v w : SSet.{u}).obj m) :
    σ.1 ∈ (landing D).obj m ↔ ∀ (L : SimplexCategoryᵒᵖ) (T : Chain.{u} m.unop L),
      ∃ ψ : (point w ⟶[SSet.{0}] D.obj).obj L,
        compAt ψ (constAt D.hom L) = chainValue σ.2 T := by
  have key : ∀ {A B : C} (eA : A = point w) (eB : point v = B) {L : SimplexCategoryᵒᵖ}
      (f : (A ⟶[SSet.{0}] B).obj L) {g : (point w ⟶[SSet.{0}] point v).obj L}, f ≍ g →
      ((∃ ψ : (A ⟶[SSet.{0}] (D.ofEq eB).obj).obj L,
          compAt ψ (constAt (D.ofEq eB).hom L) = f) ↔
        ∃ ψ : (point w ⟶[SSet.{0}] D.obj).obj L, compAt ψ (constAt D.hom L) = g) := by
    intro A B eA eB L f g hfg
    subst eA eB
    obtain rfl := eq_of_heq hfg
    rfl
  refine ⟨fun h L T ↦ ?_, fun h z z' e hw hz L p ↦ ?_⟩
  · exact (key (fibre_obj σ.2 _) (point_eq σ.1 _ rfl) _ (castHom_heq _ _ _).symm).1
      (h (pt (T.top 0).castSucc) (pt (Fin.last _)) (point_eq σ.1 _ rfl) rfl
        (Fin.castSucc_lt_last _).ne L (pathOf T))
  · obtain ⟨⟨a⟩⟩ := z
    obtain ⟨⟨b⟩⟩ := z'
    obtain rfl : b = Fin.last _ := hw
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 hz
    exact (key (fibre_obj σ.2 a) e _ (app_heq_chainValue σ.2 p)).2 (h L (chainOf p))

/-- The space of maps between the objects of two vertices mapping to the fibre. -/
noncomputable def fibreUnit
    (v w : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)) :
    SSet.uliftFunctor.{u, 0}.obj (point w ⟶[SSet.{0}] point v) ⟶ (fibre v w : SSet.{u}) :=
  cubeUnit _ ≫ (fibreIso v w).inv

/-- The space of maps between the objects of two vertices is weakly the fibre of the slice. -/
theorem isWeakEquivalence_fibreUnit [SSet.KanComplex (point w ⟶[SSet.{0}] point v)] :
    IsWeakEquivalence (fibreUnit v w) := by
  have := SSet.kanComplex_uliftFunctor.{u} (point w ⟶[SSet.{0}] point v)
  exact isWeakEquivalence_cubeUnit.comp (.of_isIso _)

/-- The values on chains of a point of the space of maps are its restrictions along the last
vertices. -/
theorem chainValue_fibreUnit {m L : SimplexCategoryᵒᵖ}
    (f : (SSet.uliftFunctor.{u, 0}.obj (point w ⟶[SSet.{0}] point v)).obj m)
    (T : Chain.{u} m.unop L) :
    chainValue ((fibreUnit v w).app m f).2 T =
      (point w ⟶[SSet.{0}] point v).map
        (Quiver.Hom.op (SimplexCategory.Hom.mk ⟨T.top, T.top_mono⟩ : L.unop ⟶ m.unop)) f.down := by
  let M := SSet.uliftFunctor.{u, 0}.obj (point w ⟶[SSet.{0}] point v)
  have h : valueMap ((fibreUnit v w).app m f) = (cubeUnit M).app m f :=
    valueMap_ofCube ((cubeUnit M).app m f)
  have h' : ((valueMap ((fibreUnit v w).app m f)).app L T).down =
      ((SSet.yonedaEquiv.symm f).app L ((lastVertex.app m.unop).app L T)).down := by
    rw [h]
    rfl
  refine h'.trans ?_
  rfl

end Canon.coherentNerve
