import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.BottomModification
import Canon.Lemmas.MainEquivalence.Parabolic.PoleTargets

/-!
# Poles of the modification of two bundles of a chain

Two bundles with a common restriction give a modification. Its poles do not change if another bundle
over an isomorphic algebra takes the place of its target. So the poles of the first modification of
a chain do not change along maps of chains over isomorphisms of algebras.

## Main results

* `MainEquivalence.hasPolesLE_ofBundleMaps_iff`: isomorphic targets.
* `MainEquivalence.hasPolesLE_bottomModification_iff`: maps of chains.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] {I : Type u}
  [Fintype I]

section Targets

variable {E E' C : BunPoint X (hopfGroup k H)}

/-- The poles of a modification bound those of one of a bundle that maps to its target. -/
theorem HasPolesLE.of_bunPointHom {x : I → (testScheme E.algebra ⟶ X)} {φ : E.algebra ⟶ C.algebra}
    {x' : I → (testScheme E'.algebra ⟶ X)} {φ' : E'.algebra ⟶ C.algebra} (m : E ⟶ E')
    (hx : ∀ i, x' i = testHom (BunPoint.Hom.map m) ≫ x i) (hφ : BunPoint.Hom.map m ≫ φ' = φ)
    {o : MapOver (graphsComplementι (paramTuple x φ.hom)) (E.torsor.pullback (offToBase x φ.hom))
      C.torsor}
    {o' : MapOver (graphsComplementι (paramTuple x' φ'.hom))
      (E'.torsor.pullback (offToBase x' φ'.hom)) C.torsor}
    (h : ∀ {Z : Over (Spec (CommRingCat.of k))}
      {p : Z ⟶ (E'.torsor.pullback (offToBase x' φ'.hom)).tot}
      {q : Z ⟶ (E.torsor.pullback (offToBase x φ.hom)).tot},
      q ≫ E.torsor.pullbackFst _ = p ≫ E'.torsor.pullbackFst _ ≫ (BunPoint.Hom.torsor m).hom →
        q ≫ (E.torsor.pullback _).proj ≫ graphsComplementι _ =
          p ≫ (E'.torsor.pullback _).proj ≫ graphsComplementι _ → q ≫ o.hom = p ≫ o'.hom)
    {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) {v : I → ℤ}
    (ho : HasPolesLE v c o') : HasPolesLE v c o :=
  HasPolesLE.of_target (M := ⟨φ.hom, C.torsor, o⟩) (M' := ⟨φ'.hom, C.torsor, o'⟩)
    (funext fun i ↦ (hx i).symm) (BunPoint.Hom.torsor m) (congrArg CommAlgCat.Hom.hom hφ)
    (.idMap _ rfl) (fun {_ p _} h₁ h₂ ↦ (h h₁ h₂).trans
      (congrArg (p ≫ ·) (Category.comp_id _).symm)) hc ho

variable {D : Over (Spec (CommRingCat.of k))} {T : SchemeTorsor (hopfGroup k H) D}
  {x : I → (testScheme E.algebra ⟶ X)} {φ : E.algebra ⟶ C.algebra}
  {bs : D ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op C.algebra)}
  {bt : D ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op E.algebra)}
  {s : MapOver bs T C.torsor} {t : MapOver bt T E.torsor}
  {a : graphsComplement (paramTuple x φ.hom) ⟶ D}
  {hs : a ≫ bs = graphsComplementι (paramTuple x φ.hom)} {ht : a ≫ bt = offToBase x φ.hom}
  {x' : I → (testScheme E'.algebra ⟶ X)} {φ' : E'.algebra ⟶ C.algebra}
  {bt' : D ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op E'.algebra)}
  {t' : MapOver bt' T E'.torsor} {a' : graphsComplement (paramTuple x' φ'.hom) ⟶ D}
  {hs' : a' ≫ bs = graphsComplementι (paramTuple x' φ'.hom)}
  {ht' : a' ≫ bt' = offToBase x' φ'.hom}

/-- The poles of the modification of two bundles with a common restriction bound those for a bundle
that maps to the target. -/
theorem HasPolesLE.of_ofBundleMaps (m : E ⟶ E')
    (hx : ∀ i, x' i = testHom (BunPoint.Hom.map m) ≫ x i) (hφ : BunPoint.Hom.map m ≫ φ' = φ)
    (hm : t'.hom ≫ (BunPoint.Hom.torsor m).hom = t.hom)
    (ha : ∀ {Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ graphsComplement (paramTuple x' φ'.hom)}
      {q : Z ⟶ graphsComplement (paramTuple x φ.hom)},
      q ≫ graphsComplementι _ = p ≫ graphsComplementι _ → q ≫ a = p ≫ a')
    {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) {v : I → ℤ}
    (h : HasPolesLE v c (ofBundleMaps x' φ' s t' a' hs' ht').off) :
    HasPolesLE v c (ofBundleMaps x φ s t a hs ht).off := by
  refine h.of_bunPointHom m hx hφ (fun {Z p q} h₁ h₂ ↦ ?_) hc
  let L := t.lift (MapOver.ofPullback E.torsor (offToBase x φ.hom)) a ht
  let L' := t'.lift (MapOver.ofPullback E'.torsor (offToBase x' φ'.hom)) a' ht'
  have h₃ : L.hom ≫ t.hom = E.torsor.pullbackFst _ := MapOver.lift_hom_fst _ _ _ _
  have h₄ : L'.hom ≫ t'.hom = E'.torsor.pullbackFst _ := MapOver.lift_hom_fst _ _ _ _
  have hL : q ≫ L.hom = p ≫ L'.hom := t.isPullback.hom_ext
    (by rw [Category.assoc, h₃, h₁, Category.assoc, ← hm, reassoc_of% h₄])
    (by
      rw [Category.assoc, L.isPullback.w, Category.assoc, L'.isPullback.w]
      exact (Category.assoc _ _ _).symm.trans ((ha (((Category.assoc _ _ _).trans h₂).trans
        (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _)))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.hom) hL).trans (Category.assoc _ _ _))

/-- **The poles of the modification of two bundles with a common restriction** do not change if an
isomorphic bundle takes the place of the target. -/
theorem hasPolesLE_ofBundleMaps_iff (m : E ⟶ E') [IsIso (BunPoint.Hom.map m)]
    (hx : ∀ i, x' i = testHom (BunPoint.Hom.map m) ≫ x i) (hφ : BunPoint.Hom.map m ≫ φ' = φ)
    (hm : t'.hom ≫ (BunPoint.Hom.torsor m).hom = t.hom)
    (ha : ∀ {Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ graphsComplement (paramTuple x' φ'.hom)}
      {q : Z ⟶ graphsComplement (paramTuple x φ.hom)},
      q ≫ graphsComplementι _ = p ≫ graphsComplementι _ → q ≫ a = p ≫ a')
    {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) {v : I → ℤ} :
    HasPolesLE v c (ofBundleMaps x φ s t a hs ht).off ↔
      HasPolesLE v c (ofBundleMaps x' φ' s t' a' hs' ht').off := by
  have := BunPoint.isStronglyCocartesian m
  have : IsIso ((BunPoint.toAlgebra X (hopfGroup k H)).map m) :=
    inferInstanceAs (IsIso (BunPoint.Hom.map m))
  have : IsIso m := Functor.IsStronglyCocartesian.isIso_of_base_isIso (BunPoint.toAlgebra X _)
    ((BunPoint.toAlgebra X _).map m) m
  have h₁ : BunPoint.Hom.map m ≫ BunPoint.Hom.map (inv m) = 𝟙 _ :=
    congrArg BunPoint.Hom.map (IsIso.hom_inv_id m)
  have h₂ : BunPoint.Hom.map (inv m) ≫ BunPoint.Hom.map m = 𝟙 _ :=
    congrArg BunPoint.Hom.map (IsIso.inv_hom_id m)
  have h₃ : (BunPoint.Hom.torsor m).hom ≫ (BunPoint.Hom.torsor (inv m)).hom = 𝟙 _ :=
    congrArg (fun m ↦ (BunPoint.Hom.torsor m).hom) (IsIso.inv_hom_id m)
  refine ⟨.of_ofBundleMaps (inv m) (fun i ↦ ?_) (by rw [← hφ, reassoc_of% h₂])
    (by rw [← hm, Category.assoc, h₃, Category.comp_id]) (fun h ↦ (ha h.symm).symm) hc,
    .of_ofBundleMaps m hx hφ hm ha hc⟩
  rw [hx, ← Category.assoc, ← PuncturedDiscData.testHom_comp, h₁]
  simp [testHom]

end Targets

variable {V V' W W' U U' : GlobalChain.{u, w} X (hopfGroup k H)} {f : GlobalChain.Hom W U}
  {g : GlobalChain.Hom V U} [IsIso f.map] {d : GlobalCut W.operation} {c : GlobalCut V.operation}
  {N : GlobalNode U.operation} {h₁ : c.1 ≤ N.lift g.operation} {h₂ : d.1 ≤ N.lift f.operation}
  {ψ : V.algebra ⟶ W.algebra} {hψ : ψ ≫ f.map = g.map} {x : I → (testScheme V.algebra ⟶ X)}
  {hN : ∀ i ∈ N.punctured, ∃ j : I, testHom (inv f.map) ≫ U.points i = paramTuple x ψ.hom j}
  {f' : GlobalChain.Hom W' U'} {g' : GlobalChain.Hom V' U'} [IsIso f'.map]
  {d' : GlobalCut W'.operation} {c' : GlobalCut V'.operation} {N' : GlobalNode U'.operation}
  {h₁' : c'.1 ≤ N'.lift g'.operation} {h₂' : d'.1 ≤ N'.lift f'.operation}
  {ψ' : V'.algebra ⟶ W'.algebra} {hψ' : ψ' ≫ f'.map = g'.map}
  {x' : I → (testScheme V'.algebra ⟶ X)}
  {hN' : ∀ i ∈ N'.punctured, ∃ j : I, testHom (inv f'.map) ≫ U'.points i =
    paramTuple x' ψ'.hom j}

/-- **The poles of the modification of two bundles of a chain** do not change along maps of chains
over isomorphisms of algebras. -/
theorem hasPolesLE_bottomModification_iff (e : GlobalChain.Hom W W') [IsIso e.map]
    (r : GlobalChain.Hom V V') [IsIso r.map] (j : GlobalChain.Hom U U')
    (hd : d.1 ≤ d'.1.lift e.operation) (hc : c.1 ≤ c'.1.lift r.operation)
    (hj : N ≤ N'.lift j.operation) (hf : e.comp f' = f.comp j) (hg : r.comp g' = g.comp j)
    (hx : ∀ i, x' i = testHom r.map ≫ x i) {n : ℕ} {C : Fin n → Fin n → H}
    (hC : FDComod.IsComatrix (k := k) C) {a : I → ℤ} :
    HasPolesLE a C (bottomModification f g d c N h₁ h₂ ψ hψ x hN).off ↔
      HasPolesLE a C (bottomModification f' g' d' c' N' h₁' h₂' ψ' hψ' x' hN').off := by
  have h₃ : r.map ≫ g'.map = g.map ≫ j.map := congrArg GlobalChain.Hom.map hg
  have h₄ : e.map ≫ f'.map = f.map ≫ j.map := congrArg GlobalChain.Hom.map hf
  have hm : r.map ≫ ψ' = ψ ≫ e.map := by
    rw [← cancel_mono f'.map, Category.assoc, hψ', h₃, Category.assoc, h₄, reassoc_of% hψ]
  have h₅ : c.1 ≤ N'.lift (g.comp j).operation := h₁.trans
    ((GlobalNode.lift_monotone g.operation hj).trans
      (GlobalNode.lift_comp g.operation j.operation N').ge)
  have hN'' (i) (hi : i ∈ N'.punctured) : ∃ i₀ : I, testHom (inv f'.map) ≫ U'.points i =
      paramTuple x (ψ ≫ e.map).hom i₀ := (hN' i hi).imp fun i₀ h ↦ h.trans (by
    change algHomEquivSpec ψ'.hom ≫ x' i₀ = algHomEquivSpec (ψ ≫ e.map).hom ≫ x i₀
    rw [← hm, hx, algHomEquivSpec_eq_testHom, algHomEquivSpec_eq_testHom,
      PuncturedDiscData.testHom_comp]
    exact (Category.assoc _ _ _).symm)
  have hψ'' : (ψ ≫ e.map) ≫ f'.map = (g.comp j).map := by
    rw [← hm, Category.assoc, hψ']
    exact h₃
  have hp : Modification.IsPush e.map.hom (bottomModification f g d c N h₁ h₂ ψ hψ x hN)
      (bottomModification f' (g.comp j) d' c N' h₅ h₂' (ψ ≫ e.map) hψ'' x hN'') :=
    isPush_bottomModification e j f' hd hj hf rfl rfl
  have h₆ : HasPolesLE a C (bottomModification f g d c N h₁ h₂ ψ hψ x hN).off ↔ HasPolesLE a C
      (bottomModification f' (g.comp j) d' c N' h₅ h₂' (ψ ≫ e.map) hψ'' x hN'').off :=
    ⟨fun h ↦ h.of_isPush hC hp, fun h ↦ h.of_injective hp
      (ConcreteCategory.bijective_of_isIso e.map).1⟩
  have h₇ : c.1 ≤ N'.lift (r.comp g').operation := by
    rw [hg]
    exact h₅
  have h₈ : (sourceMap g' c' N' h₁').hom ≫ (BunPoint.Hom.torsor (GlobalChain.cutMap r hc)).hom =
      (sourceMap (g.comp j) c N' h₅).hom :=
    (sourceMap_cutMap r g' c c' hc N' h₁' h₇).trans (sourceMap_congr hg c N' _ _)
  have : IsIso (BunPoint.Hom.map (GlobalChain.cutMap r hc)) := inferInstanceAs (IsIso r.map)
  refine h₆.trans (hasPolesLE_ofBundleMaps_iff (GlobalChain.cutMap r hc) hx hm h₈
    (fun {Z p q} h ↦ graphsComplement.hom_ext ?_) hC)
  rw [Category.assoc, Category.assoc, offToDomain_ι, offToDomain_ι, ← Category.assoc, h,
    Category.assoc]

end MainEquivalence

end
