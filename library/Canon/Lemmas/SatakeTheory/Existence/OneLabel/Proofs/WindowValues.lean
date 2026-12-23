import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Devissage
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.ZeroValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceDGPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelDetection
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowCrystals
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalEquivalence

/-!
# Values of crystals from lattice windows

The value of a crystal that comes from one on the lattice ambient, at a point with a loop of level
`N`, is that of the crystal on the ambient at the point of the loop.  So crystals that vanish off
the ambient of a lower level give crystals that vanish off the points of this level, and come from
their restrictions to the lower ambient.

## Main results

* `SatakeTheory.OneLabel.WindowFunctor.exists_homologyVanishes_iff`: the values.
* `SatakeTheory.OneLabel.WindowFunctor.succ`: the change of the level.
-/

noncomputable section

universe u v w

open CategoryTheory Opposite AlgebraicGeometry LanglandsStatement LanglandsTheory DerivedGeometry SSet
  Simplicial
open DerivedGeometry.ClassicalPrestack (restrictPointsι deRhamMap classicalPointAt)
open DerivedGeometry.Prestack (valueTuple)

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {I : Type v}
  {T : ClassicalPrestack k} {ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I}

/-- Points with loops push forward along maps of their algebras. -/
theorem exists_map_loops (b : T.obj) {R : CommAlgCat.{u} k} (φ : LoopChain.base (ℓ.obj b) ⟶ R) :
    ∃ (b' : T.obj) (χ : b ⟶ b') (e : LoopChain.base (ℓ.obj b') = R),
      (LoopChain.Hom.change (ℓ.map χ)).base ≫ eqToHom e = φ := by
  obtain ⟨b', χ, hχ⟩ := T.exists_lift b (eqToHom (ℓ.w_obj b).symm ≫ φ)
  have := ℓ.preserves_isHomLift (eqToHom (ℓ.w_obj b).symm ≫ φ) χ
  exact ⟨b', χ, _, (cancel_epi (eqToHom (ℓ.w_obj b).symm)).1 (IsHomLift.fac
    (LoopChain.overAlgebras k H I).p (eqToHom (ℓ.w_obj b).symm ≫ φ) (ℓ.map χ)).symm⟩

variable {ρ : MatrixRealisation k H} {N : ℕ} {i j : I}

/-- The point of the lattice ambient under a point of level `N`. -/
def windowAt {b : T.obj} (hb : ofLevel ℓ ρ N i j b) : (windowPoints ρ N).obj :=
  ⟨(ℓ.obj b).base, loopPointOver hb⟩

variable (ρ N) in
/-- The points of a lattice ambient off that of the level below. -/
@[reducible] def offWindow : Set (windowPoints ρ (N + 1)).obj :=
  Kashiwara.avoiding (windowPoints ρ (N + 1)) (Set.range (windowInclusion ρ N).obj)

theorem windowAt_mem_offWindow {b : T.obj} (hb : ofLevel ℓ ρ (N + 1) i j b)
    (h : b ∈ Kashiwara.avoiding T {b | ofLevel ℓ ρ N i j b}) : windowAt hb ∈ offWindow ρ N := by
  rintro ⟨R, p⟩ ⟨φ, hφ⟩ hR ⟨⟨R', x⟩, hx⟩
  obtain ⟨b', χ, rfl, he⟩ := exists_map_loops (ℓ := ℓ) b (R := R) φ
  rw [eqToHom_refl, Category.comp_id] at he
  subst he
  cases hx
  refine h b' χ (ℓ.w_obj b' ▸ hR) ?_
  have e := discJetPoints_act_loopPointOver (LoopChain.Hom.change (ℓ.map χ))
    (LoopChain.arc (ℓ.map χ) i) hb (LoopChain.arc (ℓ.map χ) j)⁻¹
  have e' := (congrArg ((ρ.discJetPoints (N + 1)).act _ _) hφ).symm.trans e
  have h' := HasLevel.of_ambientInclusion (HasLevel.mul_loops_mul _ _ hb _) (congrArg Over.Hom.left
    ((ρ.discJetPoints_act_ambientInclusion N _ _).symm.trans e'))
  rw [← LoopChain.between_eq (ℓ.map χ)] at h'
  exact h'

variable [CharZero k]

/-- The values of a crystal at the dg points over a set of points have no homology. -/
def ZeroOver (O : Set T.obj) (M : Crystals T) : Prop :=
  ∀ y, classicalPointAt y ∈ O → ∀ (n : ℤ) a,
    ((valueTuple T.deRham M.as.as y).obj a).toDGModule.HomologyVanishes n

theorem mem_zeroCrystals_iff {O : Set T.obj} {M : Crystals T} :
    M.as.as ∈ Kashiwara.zeroCrystals T O ↔ ZeroOver O M :=
  ⟨fun h y hy n => Prestack.homologyVanishes_of_mem_zeroSections
      (O := Kashiwara.deRhamSet T O) (F := M.as.as) h (y := y) hy n,
    fun h => Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes M.as.as h⟩

variable {𝒞 : Type w} [Category* 𝒞]

/-- **The values of a window functor** at a point with a loop are those of the crystal on the
lattice ambient at the point of the loop. -/
theorem WindowFunctor.exists_homologyVanishes_iff {m : ℕ} {hm : 2 * N ≤ m}
    {C : 𝒞 ⥤ Crystals (windowPoints ρ N)} (S : WindowFunctor ρ ℓ i j hm C)
    {y : (Prestack.dgPoints T.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : ofLevel ℓ ρ N i j (classicalPointAt y)) :
    ∃ x, classicalPointAt x = windowAt hy ∧ ∀ c (n : ℤ),
      (∀ a, ((valueTuple T.deRham (S.functor.obj c).as.as y).obj a).toDGModule.HomologyVanishes n) ↔
        ∀ a, ((valueTuple (windowPoints ρ N).deRham (C.obj c).as.as x).obj
          a).toDGModule.HomologyVanishes n := by
  obtain ⟨q, hq, hqc⟩ := exists_dgPoint_lift
    (restrictPointsι T (ofLevel ℓ ρ N i j) ofLevel_of_hom) y (w := ⟨_, hy⟩) rfl
  obtain ⟨x, hx, hxc⟩ := exists_dgPoint_lift (windowAtlas ρ hm)
    ((Prestack.dgPointsMap (deRhamMap (levelWindow ℓ ρ i j hm))).app _ q) (w := windowAt hy) (by
      rw [classicalPointAt_dgPointsMap, hqc]
      rfl)
  have e₀ := fun F => Prestack.valueTuple_pullback (deRhamMap (restrictPointsι T (ofLevel ℓ ρ N i j)
    ofLevel_of_hom)) F q
  have e₁ := fun F => Prestack.valueTuple_pullback (deRhamMap (levelWindow ℓ ρ i j hm)) F q
  have e₂ := fun F => Prestack.valueTuple_pullback (deRhamMap (windowAtlas ρ hm)) F x
  rw [hq] at e₀
  rw [hx] at e₂
  refine ⟨x, hxc, fun c n => ?_⟩
  have key {F G : SemifreeTuple k} (e : F = G) : (∀ a, (F.obj a).toDGModule.HomologyVanishes n) ↔
      ∀ a, (G.obj a).toDGModule.HomologyVanishes n := by
    rw [e]
  exact (key (e₀ (S.functor.obj c).as.as).symm).trans
    ((forall_homologyVanishes_iff_of_hoObj_iso (S.iso.app c) q n).trans
      ((key ((e₁ (S.descended.obj c).as.as).trans (e₂ (S.descended.obj c).as.as).symm)).trans
        (forall_homologyVanishes_iff_of_hoObj_iso (S.descendedIso.app c) x n)))

/-- **Window functors of crystals that vanish off a lower level** vanish off it. -/
theorem WindowFunctor.supportedAt_of_zeroOver {m : ℕ} {hm : 2 * (N + 1) ≤ m}
    {C : 𝒞 ⥤ Crystals (windowPoints ρ (N + 1))} (S : WindowFunctor ρ ℓ i j hm C) {c : 𝒞}
    (h : ZeroOver (offWindow ρ N) (C.obj c)) : supportedAt ρ ℓ i j N (S.functor.obj c) := by
  refine mem_zeroCrystals_iff.2 fun y hy n => ?_
  refine (cutOut_ofLevel ℓ ρ (N + 1) i j).homologyVanishes_of_subset (𝟙 _) (S.functor.obj c).as.as
    (Q := Kashiwara.deRhamSet T (Kashiwara.avoiding T {b | ofLevel ℓ ρ N i j b}))
    (cutOut_ofLevel ℓ ρ N i j).deRhamSet_open_closed (fun z hz hz' n => ?_) (fun z _ hz' n => ?_)
    (y := y) hy n
  · have hl : ofLevel ℓ ρ (N + 1) i j (classicalPointAt z) := hz'
    obtain ⟨x, hx, hv⟩ := S.exists_homologyVanishes_iff hl
    refine (hv c n).2 (h x ?_ n)
    rw [hx]
    exact windowAt_mem_offWindow hl hz
  · exact mem_zeroCrystals_iff.1 (S.property c) z hz' n

/-- A window functor of crystals that vanish off a lower level is one at that level. -/
def WindowFunctor.succ {m : ℕ} {hm : 2 * (N + 1) ≤ m}
    {C : 𝒞 ⥤ Crystals (windowPoints ρ (N + 1))} (S : WindowFunctor ρ ℓ i j hm C)
    (h : ∀ c, ZeroOver (offWindow ρ N) (C.obj c)) :
    WindowFunctor ρ ℓ i j (N := N) (m := m) (by omega)
      (C ⋙ crystalPullback (windowInclusion ρ N)) :=
  have hs : (levelChainsSucc ℓ ρ N i j).comp (restrictPointsι T (ofLevel ℓ ρ (N + 1) i j)
      ofLevel_of_hom) = restrictPointsι T (ofLevel ℓ ρ N i j) ofLevel_of_hom := rfl
  changeCrystals hs (levelWindow_includeQuotient ℓ ρ i j hm) (windowAtlas_includeQuotient ρ hm) S
    fun c => S.supportedAt_of_zeroOver (h c)

end SatakeTheory.OneLabel

end
