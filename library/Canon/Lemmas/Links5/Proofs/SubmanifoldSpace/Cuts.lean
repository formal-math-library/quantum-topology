import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.Stabilise
import Canon.Lemmas.HigherCat.SimplexPairs
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.Scanning
import Canon.Published5.CutsToLong

/-!
# Forgetting the cuts of long manifolds

The cuts of a long manifold can be moved up to larger ones, so that in each dimension of the
parameters the manifolds with cuts model those that have a continuous regular level. These model
all long manifolds, since a regular level is one for all nearby parameters.

## Main results

* `Links5.SubmanifoldSpace.isWeakEquivalence_forgetCuts_theta`
-/

open CategoryTheory MonoidalCategory Simplicial
open Bundle Published5 HigherCat CobordismProgram CobordismProgram.Bisimplicial
open scoped Topology

noncomputable section

namespace Links5.SubmanifoldSpace

variable {X : Type} (F : Type) (E : X → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] (d q : ℕ)

/-- The singular simplices of the spaces of long manifolds with cuts, by their dimension. -/
abbrev cutChains : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  (cutSets F E d q ⋙ TopCat.toSSet).flip

variable {F E d q}

/-- A simplex of long manifolds with cuts as a continuous map. -/
abbrev cutMap {l p : SimplexCategoryᵒᵖ} (z : ((cutChains F E d q).obj l).obj p) :
    C(stdSimplex ℝ (Fin (l.unop.len + 1)), CutManifold F E d q p.unop.len) :=
  (TopCat.of _).toSSetObjEquiv l z

/-- A manifold with cuts is determined by the manifold and the cuts. -/
theorem cutManifold_ext {p : ℕ} {x y : CutManifold F E d q p} (h : x.manifold = y.manifold)
    (h' : x.level = y.level) : x = y := by
  cases x
  cases y
  congr

/-- Two maps to the chains of cuts over the same manifolds are homotopic when the levels of one
are below those of the other. -/
theorem mk_eq_of_cuts_le {l : SimplexCategoryᵒᵖ} {W : SSet.{0}}
    (f g : W ⟶ (cutChains F E d q).obj l)
    (h : ∀ p (w : W.obj p) s, (cutMap (f.app p w) s).manifold = (cutMap (g.app p w) s).manifold ∧
      (cutMap (f.app p w) s).level ≤ (cutMap (g.app p w) s).level) :
    HomotopyClass.mk f = HomotopyClass.mk g := by
  have hf : ∀ {p p' : SimplexCategoryᵒᵖ} (α : p ⟶ p') (w : W.obj p) (f : W ⟶ _),
      f.app p' (W.map α w) = ((cutChains F E d q).obj l).map α (f.app p w) :=
    fun α w f => NatTrans.naturality_apply f α w
  let H : W ⊗ Δ[1] ⟶ (cutChains F E d q).obj l :=
    { app := fun p => ↾fun z => ((TopCat.of _).toSSetObjEquiv l).symm
        ⟨fun s => ⟨(cutMap (f.app p z.1) s).manifold, fun i =>
          if SSet.stdSimplex.asOrderHom z.2 i = 0 then (cutMap (f.app p z.1) s).level i
            else (cutMap (g.app p z.1) s).level i, fun i j hij => ?_, fun i => ?_⟩, ?_⟩
      naturality := fun p p' α => ConcreteCategory.hom_ext _ _ fun z => ?_ }
  · refine HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds H ?_ ?_)
    · ext p w
      refine ((TopCat.of _).toSSetObjEquiv l).injective (ContinuousMap.ext fun s =>
        cutManifold_ext rfl (funext fun i => ?_))
      exact if_pos (t := (cutMap (f.app p w) s).level i) (e := (cutMap (g.app p w) s).level i)
        (show SSet.stdSimplex.asOrderHom
          (SSet.stdSimplex.const 1 0 p : (Δ[1] : SSet.{0}).obj p) i = 0 from rfl)
    · ext p w
      refine ((TopCat.of _).toSSetObjEquiv l).injective (ContinuousMap.ext fun s =>
        cutManifold_ext (h p w s).1 (funext fun i => ?_))
      exact if_neg (t := (cutMap (f.app p w) s).level i) (e := (cutMap (g.app p w) s).level i)
        (show ¬ SSet.stdSimplex.asOrderHom
          (SSet.stdSimplex.const 1 1 p : (Δ[1] : SSet.{0}).obj p) i = 0 from
            (by decide : ¬ (1 : Fin 2) = 0))
  · have hz := (SSet.stdSimplex.asOrderHom z.2).monotone hij
    have hx := (cutMap (f.app p z.1) s).monotone_level hij
    have hy := (cutMap (g.app p z.1) s).monotone_level hij
    dsimp only
    split_ifs with hi hj
    · exact hx
    · exact hx.trans ((h p z.1 s).2 j)
    · exact absurd (le_antisymm (‹_ = (0 : Fin 2)› ▸ hz) (Fin.zero_le _)) ‹_›
    · exact hy
  · dsimp only
    split_ifs
    · exact (cutMap (f.app p z.1) s).isRegularLevel_level i
    · rw [(h p z.1 s).1]
      exact (cutMap (g.app p z.1) s).isRegularLevel_level i
  · have hc : ∀ f : W ⟶ (cutChains F E d q).obj l,
        Continuous fun s => (cutMap (f.app p z.1) s).level :=
      fun f => CutManifold.continuous_level.comp (cutMap (f.app p z.1)).continuous
    refine continuous_induced_rng.2 ((CutManifold.continuous_manifold.comp
      (cutMap (f.app p z.1)).continuous).prodMk (continuous_pi fun i => ?_))
    dsimp only
    split_ifs
    · exact (continuous_apply i).comp (hc f)
    · exact (continuous_apply i).comp (hc g)
  · refine ((TopCat.of _).toSSetObjEquiv l).injective (ContinuousMap.ext fun s =>
      cutManifold_ext ?_ (funext fun i => ?_))
    · change (cutMap (f.app p' (W.map α z.1)) s).manifold = _
      rw [hf]
      rfl
    · change ite _ ((cutMap (f.app p' (W.map α z.1)) s).level i)
        ((cutMap (g.app p' (W.map α z.1)) s).level i) = _
      rw [hf, hf]
      rfl

/-- A simplex of the space of long manifolds as a continuous map. -/
abbrev longMap {l : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj (TopCat.of (longManifolds F E d (1 + q) 1))).obj l) :
    C(stdSimplex ℝ (Fin (l.unop.len + 1)), longManifolds F E d (1 + q) 1) :=
  (TopCat.of _).toSSetObjEquiv l σ

variable (F E d q) in
/-- The families of long manifolds with a continuous regular level. -/
def levelled : (TopCat.toSSet.obj (TopCat.of (longManifolds F E d (1 + q) 1))).Subcomplex where
  obj l := {σ | ∃ a : C(stdSimplex ℝ (Fin (l.unop.len + 1)), ℝ),
    ∀ s, IsRegularLevel (longMap σ s) (a s)}
  map α _ := fun ⟨a, ha⟩ => ⟨a.comp (Canon.TopologicalSimplex.map α.unop), fun _ => ha _⟩

/-- Forgetting the cuts in each dimension. -/
def forgetChains : cutChains F E d q ⟶ (levelled F E d q : SSet.{0}) ⋙ discrete where
  app l :=
    { app := fun _ => ↾fun z => ⟨((TopCat.of _).toSSetObjEquiv l).symm
          ⟨_, CutManifold.continuous_manifold.comp (cutMap z).continuous⟩,
        ⟨fun s => (cutMap z s).level 0,
          (continuous_apply 0).comp (CutManifold.continuous_level.comp (cutMap z).continuous)⟩,
        fun s => (cutMap z s).isRegularLevel_level 0⟩
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- In each dimension the simplices with chains of cuts model the simplices with a cut. -/
theorem isWeakEquivalence_forgetChains (l : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((forgetChains (F := F) (E := E) (d := d) (q := q)).app l) := by
  choose b hb using fun σ : (levelled F E d q).obj l => σ.2
  let g : discrete.obj ((levelled F E d q).obj l) ⟶ (cutChains F E d q).obj l :=
    { app := fun _ => ↾fun σ => ((TopCat.of _).toSSetObjEquiv l).symm
        ⟨fun s => ⟨longMap σ.1 s, fun _ => b σ s, monotone_const, fun _ => hb σ s⟩,
          continuous_induced_rng.2
            ((longMap σ.1).continuous.prodMk (continuous_pi fun _ => (b σ).continuous))⟩
      naturality := fun _ _ _ => rfl }
  let m : (cutChains F E d q).obj l ⟶ (cutChains F E d q).obj l :=
    { app := fun p => ↾fun z => ((TopCat.of _).toSSetObjEquiv l).symm
        ⟨fun s => ⟨(cutMap z s).manifold, fun i =>
          max ((cutMap z s).level i) (b ((forgetChains.app l).app p z) s),
            fun i j hij => max_le_max_right _ ((cutMap z s).monotone_level hij), fun i =>
              max_rec' (IsRegularLevel _) ((cutMap z s).isRegularLevel_level i)
                (hb ((forgetChains.app l).app p z) s)⟩, by
          have h := CutManifold.continuous_manifold_level.comp (cutMap z).continuous
          exact continuous_induced_rng.2 (h.fst.prodMk (continuous_pi fun i =>
            ((continuous_apply i).comp h.snd).max (b _).continuous))⟩
      naturality := fun _ _ _ => rfl }
  exact isWeakEquivalence_of_homotopyInverse _ g
    ((mk_eq_of_cuts_le (forgetChains.app l ≫ g) m fun _ _ _ =>
      ⟨rfl, fun _ => le_max_right _ _⟩).trans
        (mk_eq_of_cuts_le (𝟙 _) m fun _ _ _ => ⟨rfl, fun _ => le_max_left _ _⟩).symm) rfl

/-- The simplices with a regular level model all simplices when some level is regular near each
parameter. -/
theorem isWeakEquivalence_levelled
    (hex : ∀ {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), longManifolds F E d (1 + q) 1)) s,
      ∃ b, ∀ᶠ s' in 𝓝 s, IsRegularLevel (f s') b) : IsWeakEquivalence (levelled F E d q).ι := by
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.AffinePullback.isWeakEquivalence_of_openCover
      (fun {m n} u σ => ((TopCat.of _).toSSetObjEquiv _).symm ((longMap σ).comp u))
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun u σ => ?_) fun n σ => ?_)
  · rintro ⟨a, ha⟩
    exact ⟨a.comp u, fun _ => ha _⟩
  · choose b hb using hex (longMap σ)
    choose U hU hUo hs using fun s => eventually_nhds_iff.1 (hb s)
    exact ⟨_, U, hUo, fun s => ⟨s, hs s⟩, fun m u s hu =>
      ⟨.const _ (b s), fun s' => hU s _ (hu ⟨s', rfl⟩)⟩⟩

/-- The long manifolds with cuts model all long manifolds. -/
theorem isWeakEquivalence_forgetCuts
    (hex : ∀ {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), longManifolds F E d (1 + q) 1)) s,
      ∃ b, ∀ᶠ s' in 𝓝 s, IsRegularLevel (f s') b) : IsWeakEquivalence (forgetCuts F E d q) := by
  let e : singularRealisation.obj (cutSets F E d q) ≅ diag.obj (cutChains F E d q) :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
  have h : forgetCuts F E d q = e.hom ≫ diag.map forgetChains ≫ diagConstIso.hom ≫
    (levelled F E d q).ι := rfl
  rw [h]
  exact (isWeakEquivalence_of_isIso _).comp ((isWeakEquivalence_diag_map _
    isWeakEquivalence_forgetChains).comp ((isWeakEquivalence_of_isIso _).comp
      (isWeakEquivalence_levelled hex)))

section Theta

variable {d q : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- A regular level of the member is a regular level of the long manifold. -/
theorem isRegularLevel_of_hasRegularLevel {b : ℝ}
    {M : longManifolds (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d (1 + q) 1}
    (h : CutsResolution.HasRegularLevel b (castMember (Nat.add_comm 1 q) M.1)) :
    IsRegularLevel M b := by
  have key : ∀ {m : ℕ} (hm : m = q + 1) (M : ThetaSpace m θ),
      CutsResolution.HasRegularLevel b (castMember hm M) → ∀ x ∈ M.manifold.1,
        x (Fin.cast hm.symm 0) = b → ∃ v ∈ HigherBord.tangentSpace M.manifold.1 x,
          v (Fin.cast hm.symm 0) ≠ 0 := by
    rintro _ rfl M h x hx hxb
    obtain ⟨v, hv, hv0⟩ := h x ((carrier_toMember M).ge hx) hxb
    refine ⟨v, ?_, hv0⟩
    rw [← tangentSpan_eq_tangentSpace M.manifold.2.2.2 hx, ← carrier_toMember M]
    exact hv
  exact key _ M.1 h

/-- Forgetting the cuts is a weak equivalence at each stage. -/
theorem isWeakEquivalence_forgetCuts_theta :
    IsWeakEquivalence (forgetCuts (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d q) :=
  isWeakEquivalence_forgetCuts fun f s => by
    obtain ⟨b, -, hb⟩ := CutsResolution.exists_regular_level
      (isMember_castMember_longManifolds (Nat.add_comm 1 q) f) s 0
    exact ⟨b, hb.mono fun s' h => isRegularLevel_of_hasRegularLevel h⟩

end Theta

end Links5.SubmanifoldSpace
