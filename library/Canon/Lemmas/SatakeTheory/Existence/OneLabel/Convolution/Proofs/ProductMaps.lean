import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.LoopProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.LoopMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphCrystals
import Canon.Lemmas.SatakeTheory.OpenWindow.Ambient

/-!
# Maps of products of sheaves on loops and on graphs

Let products of sheaves on graphs come from compact crystals that vanish off the loci of loops and
have no maps to negative shifts.  Then the maps out of them are seen on loops, and those of the
sheaves that agree with them on families of graphs up to jets are seen on families.

## Main definitions and results

* `SatakeTheory.OneLabel.HasCompactMaps`: the condition.
* `SatakeTheory.OneLabel.detectsPairs`, `SatakeTheory.OneLabel.detectsTriples`: products of two and of
  three sheaves.
-/

noncomputable section

universe w u v x y

open CategoryTheory Limits SSet InfinityCat DerivedGeometry AlgebraicGeometry LanglandsStatement
  LanglandsSatake MonoidalCategory Opposite
open DerivedGeometry.Prestack (schemeDeRham)
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap deRhamMap)
open InfinityCat.Operators (underlyingToColoursIso)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open LanglandsTheory.Kashiwara (zeroCrystals avoiding CutOut)
open DerivedGeometry.ClosedSupport (pointRange)
open LanglandsSpectral (sheafColours toSheafColours colourPullback
  isSymmetricMonoidalFunctor_pullback)

namespace SatakeTheory

open OneLabel (Crystals crystalPullback)

section

variable {ℬ : Type*} [Category* ℬ] {𝒞 : ℬ → Type*} [∀ X, Category* (𝒞 X)]
  [∀ X, MonoidalCategory (𝒞 X)] {pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
  [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Monoidal] (κ : PullbackComp pull)
  {S T S₁ T₁ S₂ T₂ S₃ T₃ S₄ T₄ : ℬ} {Z : Zigzag S T} {W₁ : Zigzag S₁ T₁} {W₂ : Zigzag S₂ T₂}
  {W₃ : Zigzag S₃ T₃} {W₄ : Zigzag S₄ T₄} {s₁ : S ⟶ S₁} {t₁ : T ⟶ T₁} {s₂ : S ⟶ S₂} {t₂ : T ⟶ T₂}
  {s₃ : S ⟶ S₃} {t₃ : T ⟶ T₃} {s₄ : S ⟶ S₄} {t₄ : T ⟶ T₄} {A₁ : 𝒞 S₁} {A₂ : 𝒞 S₂} {A₃ : 𝒞 S₃}
  {A₄ : 𝒞 S₄} {B₁ : 𝒞 T₁} {B₂ : 𝒞 T₂} {B₃ : 𝒞 T₃} {B₄ : 𝒞 T₄} (X₁ : Zigzag.Link pull W₁ A₁ B₁)
  (X₂ : Zigzag.Link pull W₂ A₂ B₂) (X₃ : Zigzag.Link pull W₃ A₃ B₃) (X₄ : Zigzag.Link pull W₄ A₄ B₄)
  (f₁ : Zigzag.Hom Z W₁ s₁ t₁) (f₂ : Zigzag.Hom Z W₂ s₂ t₂) (f₃ : Zigzag.Hom Z W₃ s₃ t₃)
  (f₄ : Zigzag.Hom Z W₄ s₄ t₄) {Q : 𝒞 T → 𝒞 T → Prop}
  (h : ∀ X X' : Z.second.Objects pull, Q X.snd X'.snd →
    Function.Bijective ((pull Z.fst').map : (X.fst ⟶ X'.fst) → _))

include κ h

/-- Maps of products of two objects on the common foot of a zigzag. -/
theorem bijective_mid_pair
    (hQ : Q ((pull t₁).obj B₁ ⊗ (pull t₂).obj B₂) ((pull t₃).obj B₃)) :
    Function.Bijective ((pull Z.fst').map : ((pull f₁.mid).obj X₁.mid ⊗
      (pull f₂.mid).obj X₂.mid ⟶ (pull f₃.mid).obj X₃.mid) → _) :=
  h (Roof.tensorObject (Roof.pullObject κ f₁.second X₁.second)
    (Roof.pullObject κ f₂.second X₂.second)) (Roof.pullObject κ f₃.second X₃.second) hQ

/-- Maps of products of three objects on the common foot of a zigzag. -/
theorem bijective_mid_triple (hQ : Q (((pull t₁).obj B₁ ⊗ (pull t₂).obj B₂) ⊗ (pull t₃).obj B₃)
      ((pull t₄).obj B₄)) :
    Function.Bijective ((pull Z.fst').map : (((pull f₁.mid).obj X₁.mid ⊗
      (pull f₂.mid).obj X₂.mid) ⊗ (pull f₃.mid).obj X₃.mid ⟶ (pull f₄.mid).obj X₄.mid) → _) :=
  h (Roof.tensorObject (Roof.tensorObject (Roof.pullObject κ f₁.second X₁.second)
    (Roof.pullObject κ f₂.second X₂.second)) (Roof.pullObject κ f₃.second X₃.second))
      (Roof.pullObject κ f₄.second X₄.second) hQ

end

section

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type u}
  {Y Z W : Over (Spec (CommRingCat.of k))} {a : F ⟶ (Scheme.schemePoints (.of k)).obj Y}
  {b : F ⟶ (Scheme.schemePoints (.of k)).obj Z} {c : F ⟶ (Scheme.schemePoints (.of k)).obj W}
  {N : F ⟶ (Scheme.schemePoints (.of k)).obj ((Y ⨯ Z) ⨯ W)}

/-- The composite of three points. -/
theorem comp_map_prodMap_comp (h : N = liftPoints (liftPoints a b) c)
    {V V' : Over (Spec (CommRingCat.of k))} {q : Y ⨯ Z ⟶ V} {q' : V ⨯ W ⟶ V'}
    {v : F ⟶ (Scheme.schemePoints (.of k)).obj V} {v' : F ⟶ (Scheme.schemePoints (.of k)).obj V'}
    (hv : liftPoints a b ≫ (Scheme.schemePoints (.of k)).map q = v)
    (hv' : liftPoints v c ≫ (Scheme.schemePoints (.of k)).map q' = v') :
    N ≫ (Scheme.schemePoints (.of k)).map (prod.map q (𝟙 W) ≫ q') = v' := by
  refine comp_map_comp ?_ hv'
  rw [← prod.lift_fst_comp_snd_comp, Category.comp_id, h]
  exact map_lift_eq_liftPoints (comp_map_comp (liftPoints_fst _ _) hv) (liftPoints_snd _ _)
end

attribute [local instance] preadditiveCrystals isEquivalence_toSheafColours

namespace OneLabel

section

variable {k : Type u} [Field k] [CharZero k] {Y : Over (Spec (CommRingCat.of k))}

/-- The first sheaf comes from a compact crystal that vanishes off a set of points and has no maps
to negative shifts of the second one. -/
def HasCompactMaps (S : Set Y.left) (F F' : sheafColours ((schemeDeRham k).obj Y)) : Prop :=
  ∃ M M' : HoCrystals (ofFunctor ((Scheme.schemePoints (.of k)).obj Y)),
    Nonempty ((toSheafColours _).obj M ≅ F) ∧ Nonempty ((toSheafColours _).obj M' ≅ F') ∧
      M.as.as ∈ zeroCrystals _ (avoiding _ {x | pointRange x ⊆ S}) ∧
      factorsFiniteSums.{u} (HoCrystals _) M ∧
      ∀ n K, IsIteratedSuspension _ (n + 1) K M'.as.as → Subsingleton (M ⟶ hoObj K)

variable [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] {S : Set Y.left}
  (hS : IsClosed S)

include hS

/-- Maps out of compact crystals are seen on covers of their support. -/
theorem HasCompactMaps.bijective {F F' : sheafColours ((schemeDeRham k).obj Y)}
    (h : HasCompactMaps S F F') {T : ClassicalPrestack k} {Φ : T.toBasedCategory ⥤ᵇ
      (ofFunctor ((Scheme.schemePoints (.of k)).obj Y)).toBasedCategory}
    (hff : ∀ a b : T.obj, _root_.IsReduced (T.p.obj b) →
      Function.Bijective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b)))
    (hΦ : CoversLocus Φ {x | pointRange x ⊆ S}) :
    Function.Bijective ((colourPullback (deRhamMap Φ)).map : (F ⟶ F') → _) := by
  obtain ⟨M, M', ⟨i⟩, ⟨i'⟩, hM, -⟩ := h
  exact bijective_map_of_square (F := toSheafColours _) (F' := toSheafColours _)
    (T := crystalPullback Φ) (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _))
    (hΦ.bijective_hoPullback_map hff (cutOut_avoiding_pointRange hS) hM) i.symm i'.symm

end

section

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [IsDomain H] {ρ : MatrixRealisation k H} {n : ℕ} {l : Fin (n + 1) → ℕ}
  (hl : Antitone l)
  (hρ : ∀ {R : CommAlgCat.{u} k} {a b N : ℕ} {g : LoopGroup k H R} (hg : HasLevel ρ N g)
    (hab : a + N ≤ b), Set.range (graphPointOver hg hab).left ⊆ graphLocus ρ a b)
  {Y : Over (Spec (CommRingCat.of k))} [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] {N : (graphFamilies ρ hl).space ⟶ (Scheme.schemePoints (.of k)).obj Y}

/-- Maps out of compact crystals are seen on families of graphs. -/
theorem HasCompactMaps.bijective_families
    (hN : ∀ a b : (familyPoints ρ hl).obj, Function.Bijective ((ofFunctorMap N).map : (a ⟶ b) → _))
    {S : Set Y.left} (hS : IsClosed S) (hcov : CoversLocus (ofFunctorMap N) {x | pointRange x ⊆ S})
    (X X' : (loopZigzag hl hρ N).second.Objects colourPullback)
    (h : HasCompactMaps S X.snd X'.snd) :
    Function.Bijective ((colourPullback (loopZigzag hl hρ N).fst').map : (X.fst ⟶ X'.fst) → _) := by
  obtain ⟨M, M', ⟨i⟩, ⟨i'⟩, hM, hc, hMM'⟩ := h
  exact bijective_graphFamilies hl hρ hN hS hcov i i' hM hc hMM'

end

section Loops

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [IsDomain H] {ρ : MatrixRealisation k H}
  (hρ : ∀ {R : CommAlgCat.{u} k} {a b N : ℕ} {g : LoopGroup k H R} (hg : HasLevel ρ N g)
    (hab : a + N ≤ b), Set.range (graphPointOver hg hab).left ⊆ graphLocus ρ a b)

/-- The points of families at pairs of loops are their graphs. -/
theorem loopFamilies_familyPair {l : Fin 3 → ℕ} (hl : Antitone l) :
    (loopFamilies hl hρ).comp (ofFunctorMap (familyPair ρ hl)) = twoPoints ρ _ := by
  have key {y y' : ∀ L : LoopGraphs ρ fun i : Fin 2 => hl i.castSucc_lt_succ.le,
      (algSpec (.of k)).obj (op L.base) ⟶ graphAmbient ρ (l 1) (l 0) ⨯ graphAmbient ρ (l 2) (l 1)}
      (e : ∀ L, y L = y' L) (hy hy') : LoopGraphs.points y hy = LoopGraphs.points y' hy' := by
    obtain rfl : y = y' := funext e
    rfl
  exact key (fun L => congrArg₂ prod.lift (graphFamily_loopLevels hl hρ L 0)
    (graphFamily_loopLevels hl hρ L 1))
      (fun f => ((ofFunctorMap (familyPair ρ hl)).map ((loopFamilies hl hρ).map f)).2)
      fun f => ((twoPoints ρ _).map f).2

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  {G : Type u} [AddCommGroup G] [Module.Free ℤ G] [Module.Finite ℤ G]
  (hH : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H G)

include hH P

/-- Maps out of compact crystals on pairs of graphs are seen on pairs of loops. -/
theorem HasCompactMaps.bijective_loops {l : Fin 3 → ℕ} (hl : Antitone l)
    {F F' : sheafColours ((schemeDeRham k).obj (graphAmbient ρ (l 1) (l 0) ⨯
      graphAmbient ρ (l 2) (l 1)))} (h : HasCompactMaps (pairLocus ρ (l 2) (l 1) (l 0)) F F') :
    Function.Bijective ((colourPullback (deRhamMap (loopFamilies hl hρ) ≫
      (loopZigzag hl hρ (familyPair ρ hl)).snd')).map : (F ⟶ F') → _) := by
  have key {X Y : Prestack k} {f g : X ⟶ Y} (e : f = g) {F F' : sheafColours Y}
      (h : Function.Bijective ((colourPullback g).map : (F ⟶ F') → _)) :
      Function.Bijective ((colourPullback f).map : (F ⟶ F') → _) := by
    subst e
    exact h
  obtain ⟨_, _, _⟩ := OpenWindow.smoothSeparatedFiniteType_prod (graphSmooth ρ (l 1) (l 0)).property
    (graphSmooth ρ (l 2) (l 1)).property
  exact key ((LanglandsTheory.deRhamMap_comp_eq _ _).trans
    (congrArg deRhamMap (loopFamilies_familyPair hρ hl)))
    (h.bijective (pairLocus ρ _ _ _).isClosed (fun a b _ => bijective_map_twoPoints ρ _ a b)
      (coversLocus_twoPoints ρ hH P _))

end Loops

section Detects

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [IsDomain H] [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H}
  {G : Type u} [AddCommGroup G] [Module.Free ℤ G] [Module.Finite ℤ G]
  (hH : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H G)
  (hρ : ∀ {R : CommAlgCat.{u} k} {a b N : ℕ} {g : LoopGroup k H R} (hg : HasLevel ρ N g)
    (hab : a + N ≤ b), Set.range (graphPointOver hg hab).left ⊆ graphLocus ρ a b)
  {C : ℕ → Type w} [∀ n, Category.{x} (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  {Q : ∀ n, ObjectProperty (C n)} {hQ : ∀ n M, Q n M → Q (n + 1) ((F n).obj M)}
  (L : LatticeCrystals ρ hQ) {R : Type y} [CommRing R] [∀ n, Preadditive (C n)]
  [∀ n, Linear R (C n)] [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {I : Type v}
  {s : I → (eventually R F Q).FullSubcategory} {n : I → ℕ}
  (hn : ∀ i, LevelFunctors.start (s i) ≤ n i)
  {K : ∀ (i : I) {a b : ℕ}, a + n i ≤ b → sheafColours ((schemeDeRham k).obj (graphAmbient ρ a b))}
  (X : ∀ (i : I) {a b : ℕ} (h : a + n i ≤ b),
    (edgeZigzag ρ a b).Link colourPullback (loopColour L (s i)) (K i h))

include hH P hn

/-- **Maps of products of two sheaves** are seen on loops and on families of graphs. -/
theorem detectsPairs (hK : ∀ {a b c : ℕ} {i j m : I} (hi : b + n i ≤ c) (hj : a + n j ≤ b)
      (hm : a + n m ≤ c), HasCompactMaps (pairLocus ρ a b c)
        ((colourPullback ((schemeDeRham k).map prod.fst)).obj (K i hi) ⊗
          (colourPullback ((schemeDeRham k).map prod.snd)).obj (K j hj))
        ((colourPullback ((schemeDeRham k).map (graphComp ρ a b c))).obj (K m hm))) :
    DetectsPairs hρ X where
  loops {l} hl {i j m} hi hj hm := bijective_loopPair L ((Nat.add_le_add_left (hn i) _).trans hi)
    ((Nat.add_le_add_left (hn j) _).trans hj) _
  families {l} hl {i j m} hi hj hm := by
    obtain ⟨_, _, _⟩ := OpenWindow.smoothSeparatedFiniteType_prod
      (graphSmooth ρ (l 1) (l 0)).property (graphSmooth ρ (l 2) (l 1)).property
    exact bijective_mid_pair (PullbackComp.sheaves k) (X i hi) (X j hj) (X m hm) (pairFirst hρ hl)
      (pairSecond hρ hl) (pairWhole hρ hl) (HasCompactMaps.bijective_families hl hρ
        (bijective_map_familyPair hl) (pairLocus ρ _ _ _).isClosed
          (coversLocus_familyPair ρ hH P hl)) (hK hi hj hm)
  graphs hl _ _ _ hi hj hm := ((hK hi hj hm).bijective_loops hρ hH P hl).injective

/-- **Maps of products of three sheaves** are seen on loops and on families of graphs. -/
theorem detectsTriples (hK : ∀ {a b c e : ℕ} {i j g f : I} (hi : c + n i ≤ e) (hj : b + n j ≤ c)
      (hg : a + n g ≤ b) (hf : a + n f ≤ e), HasCompactMaps (tripleLocus ρ a b c e)
        (((colourPullback ((schemeDeRham k).map (prod.fst ≫ prod.fst))).obj (K i hi) ⊗
          (colourPullback ((schemeDeRham k).map (prod.fst ≫ prod.snd))).obj (K j hj)) ⊗
            (colourPullback ((schemeDeRham k).map prod.snd)).obj (K g hg))
        ((colourPullback ((schemeDeRham k).map (prod.map (graphComp ρ b c e) (𝟙 _) ≫
          graphComp ρ a b e))).obj (K f hf))) :
    DetectsTriples hρ X where
  loops {l} hl {i j g f} hi hj hg hf := (bijective_loopTriple L
    ((Nat.add_le_add_left (hn i) _).trans hi) ((Nat.add_le_add_left (hn j) _).trans hj)
      ((Nat.add_le_add_left (hn g) _).trans hg) _).injective
  families {l} hl {i j g f} hi hj hg hf := by
    obtain ⟨_, _, _⟩ := OpenWindow.smoothSeparatedFiniteType_prod
      (OpenWindow.smoothSeparatedFiniteType_prod (graphSmooth ρ (l 1) (l 0)).property
        (graphSmooth ρ (l 2) (l 1)).property) (graphSmooth ρ (l 3) (l 2)).property
    have h₀ : familyTriple ρ hl = liftPoints (liftPoints _ _) _ := rfl
    have h₁ := comp_map_fst_fst h₀
    have h₂ := comp_map_fst_snd h₀
    have h₃ := comp_map_snd h₀
    have h₄ := comp_map_prodMap_comp h₀
      (liftPoints_graphComp ρ hl (show (0 : Fin 4) < 1 by decide) (by decide))
        (liftPoints_graphComp ρ hl (by decide) (show (2 : Fin 4) < 3 by decide))
    exact (bijective_mid_triple (PullbackComp.sheaves k) (X i hi) (X j hj) (X g hg) (X f hf)
      (loopEdge hl hρ _ _ h₁) (loopEdge hl hρ _ _ h₂) (loopEdge hl hρ _ _ h₃)
      (loopEdge hl hρ _ _ h₄) (HasCompactMaps.bijective_families hl hρ
        (bijective_map_familyTriple hl) (tripleLocus ρ _ _ _ _).isClosed
          (coversLocus_familyTriple ρ hH P hl)) (hK hi hj hg hf)).injective

end Detects

end OneLabel

end SatakeTheory

end
