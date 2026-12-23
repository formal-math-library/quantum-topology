import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfScheme
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelEquations
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.WindowFunctor

/-!
# Points with loops of a given level

Let the points of a prestack have chains of loops.  Those for which the loop between two bundles
has level `N` are cut out by finitely many equations, and map to the quotient of the lattice
ambient of level `N` by jets.

## Main definitions and results

* `SatakeTheory.OneLabel.levelChains`: the points, with `SatakeTheory.OneLabel.cutOut_ofLevel`.
* `SatakeTheory.OneLabel.levelWindow`: the map.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsTheory DerivedGeometry
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι)

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {I : Type v}
  {T : ClassicalPrestack k} (ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I)
  (ρ : MatrixRealisation k H) (N : ℕ) (i j : I)

/-- The points for which the loop between two bundles has level `N`. -/
def ofLevel : ObjectProperty T.obj := fun b => LoopChain.hasLevel ρ N i j (ℓ.obj b)

variable {ℓ ρ N i j} in
theorem ofLevel_of_hom {a b : T.obj} (f : a ⟶ b) (h : ofLevel ℓ ρ N i j a) :
    ofLevel ℓ ρ N i j b :=
  LoopChain.hasLevel.map (ℓ.map f) h

theorem ofLevel_le_succ : ofLevel ℓ ρ N i j ≤ ofLevel ℓ ρ (N + 1) i j :=
  fun _ => LoopChain.hasLevel_le_succ ρ N i j _

/-- The prestack of these points. -/
abbrev levelChains : ClassicalPrestack k :=
  restrictPoints T (ofLevel ℓ ρ N i j) ofLevel_of_hom

/-- The loops of a point of level `N`. -/
def levelLoops : (levelChains ℓ ρ N i j).obj ⥤
    (LoopChain.hasLevel (k := k) (H := H) ρ N i j).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ ℓ.toFunctor) fun b => b.property

/-- The points of one level among those of the next. -/
def levelChainsSucc : (levelChains ℓ ρ N i j).toBasedCategory ⥤ᵇ
    (levelChains ℓ ρ (N + 1) i j).toBasedCategory where
  toFunctor := ObjectProperty.ιOfLE (ofLevel_le_succ ℓ ρ N i j)
  w := rfl

variable {N}

/-- **The map from the points of level `N` to the quotient of the lattice ambient by jets.** -/
def levelWindow {m : ℕ} (hm : 2 * N ≤ m) : (levelChains ℓ ρ N i j).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.quotient (jetsOnWindows ρ N hm)).toBasedCategory where
  toFunctor := levelLoops ℓ ρ N i j ⋙ LoopChain.toWindow ρ N i j hm
  w := (Functor.assoc _ _ _).trans (congrArg (ObjectProperty.ι _ ⋙ ·) ℓ.w)

theorem based_ext {𝒮 : Type*} [Category* 𝒮] {𝒳 𝒴 : BasedCategory 𝒮} {F F' : 𝒳 ⥤ᵇ 𝒴}
    (h : F.toFunctor = F'.toFunctor) : F = F' := by
  cases F
  cases F'
  cases h
  rfl

/-- The maps to the quotients by jets of different orders. -/
theorem levelWindow_truncateQuotient {m n : ℕ} (hm : 2 * N ≤ m) (h : m ≤ n) :
    (levelWindow ℓ ρ i j (hm.trans h)).comp (truncateQuotient ρ N hm h) =
      levelWindow ℓ ρ i j hm :=
  based_ext ((Functor.assoc _ _ _).trans (congrArg (levelLoops ℓ ρ N i j ⋙ ·)
    (LoopChain.toWindow_truncateQuotient ρ N i j hm h)))

theorem lift_ιOfLE {C D : Type*} [Category* C] [Category* D] (F : D ⥤ C) {P Q : ObjectProperty C}
    (hPQ : P ≤ Q) {P' Q' : ObjectProperty D} (hPQ' : P' ≤ Q') (hP : ∀ d, P' d → P (F.obj d))
    (hQ : ∀ d, Q' d → Q (F.obj d)) :
    P.lift (P'.ι ⋙ F) (fun b => hP _ b.property) ⋙ ObjectProperty.ιOfLE hPQ =
      ObjectProperty.ιOfLE hPQ' ⋙ Q.lift (Q'.ι ⋙ F) fun b => hQ _ b.property :=
  rfl

theorem levelLoops_succ :
    levelLoops ℓ ρ N i j ⋙ ObjectProperty.ιOfLE (LoopChain.hasLevel_le_succ ρ N i j) =
      (levelChainsSucc ℓ ρ N i j).toFunctor ⋙ levelLoops ℓ ρ (N + 1) i j :=
  lift_ιOfLE ℓ.toFunctor (LoopChain.hasLevel_le_succ ρ N i j) (ofLevel_le_succ ℓ ρ N i j)
    (fun _ => id) fun _ => id

/-- The maps to the quotients of one level and the next. -/
theorem levelWindow_includeQuotient {m : ℕ} (hm : 2 * (N + 1) ≤ m) :
    (levelWindow ℓ ρ i j (N := N) (m := m) (by omega)).comp (includeQuotient ρ N hm) =
      (levelChainsSucc ℓ ρ N i j).comp (levelWindow ℓ ρ i j hm) :=
  based_ext ((Functor.assoc _ _ _).trans ((congrArg (levelLoops ℓ ρ N i j ⋙ ·)
    (LoopChain.toWindow_includeQuotient ρ N i j hm)).trans ((Functor.assoc _ _ _).symm.trans
      ((congrArg (· ⋙ LoopChain.toWindow ρ (N + 1) i j hm) (levelLoops_succ ℓ ρ i j)).trans
        (Functor.assoc _ _ _)))))

variable (N)

/-- **The points of level `N` are cut out by finitely many equations at every point.** -/
theorem cutOut_ofLevel : Kashiwara.CutOut T {b | ofLevel ℓ ρ N i j b}
    (Kashiwara.avoiding T {b | ofLevel ℓ ρ N i j b}) := by
  refine Kashiwara.cutOut_avoiding fun a => ?_
  have ht := finite_levelEquations (ρ := ρ) (LoopChain.between (ℓ.obj a) i j) N
  obtain ⟨t, h⟩ := Kashiwara.exists_finset_of_eq (ℓ.w_obj a) ht.toFinset
  refine ⟨t, fun b φ => ?_⟩
  have e := hasLevel_mul_loops_mul_iff (ρ := ρ) (N := N)
    (LoopChain.Hom.change (ℓ.map φ)) (LoopChain.arc (ℓ.map φ) i)
    (LoopChain.arc (ℓ.map φ) j)⁻¹ (LoopChain.between (ℓ.obj a) i j)
  rw [← LoopChain.between_eq (ℓ.map φ)] at e
  refine (e.trans ⟨fun H x hx => ?_, fun H => ⟨fun l p q n hn =>
    H _ (ht.mem_toFinset.2 ⟨l, p, q, n, hn, Or.inl rfl⟩), fun l p q n hn =>
    H _ (ht.mem_toFinset.2 ⟨l, p, q, n, hn, Or.inr rfl⟩)⟩⟩).trans
      (h _ _ (ℓ.w_obj b) ((LoopChain.overAlgebras k H I).p.map (ℓ.map φ)) (T.p.map φ) ?_).1
  · obtain ⟨l, p, q, n, hn, rfl | rfl⟩ := ht.mem_toFinset.1 hx
    · exact H.1 l p q n hn
    · exact H.2 l p q n hn
  · rw [show (LoopChain.overAlgebras k H I).p.map (ℓ.map φ) = _ from Functor.congr_hom ℓ.w φ]
    simp

end SatakeTheory.OneLabel

end
