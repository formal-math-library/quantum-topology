import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.ClassicalLanglands.DModule.OpenDirectImage
import Canon.Lemmas.ClassicalLanglands.DModule.SupportRigidity
import Canon.Lemmas.ClassicalLanglands.SixOperations.LocalOnCover
import Canon.Lemmas.LanglandsSatake.Convolution.LocalFullFaithful

/-!
# The image of a functor which is fully faithful on an open cover is local

Let `L` take sheaves of modules on `X` to sheaves of modules on `Y`, let `F` take opens to opens,
keeping intersections and covers, and let `U` be a finite cover of `X`. Suppose that on the members
`V` of a class of opens closed under intersections `L` inverts, over `F V`, the unit `N ⟶ E_V N`
into the extension from `V` and that the maps `M ⟶ E_V N` are the maps `L M ⟶ L (E_V N)` over
`F V`, for modules with a property `P`. If a module `N` is over each `F (U i)` the image of a
module `T i` with `P`, then it is the image of one: the transition maps of the `T i` are the
unique ones over the intersections, so the `T i` glue, and so do the isomorphisms.

This gives the essential image of the lift of modules on lattices to graphs from its local form.

## Main results

* `LanglandsSatake.bijective_comp_into_extendFromOpen`: maps into an extension only see the open.
* `LanglandsSatake.exists_iso_of_local_essImage`: the criterion.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Extension

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {A B N : SheafOfModules.{u} R} {W : Opens X}

/-- The extension from `W` has the sections of the module inside `W`. -/
theorem bijective_extendFromOpenUnit_app_of_le {W' : Opens X} (h : W' ≤ W) :
    Function.Bijective (((extendFromOpenUnit W R).app N).val.app (op W')) := by
  have h1 : ∀ {V₁ V₂ : Opens X} (a : V₁ ≤ V₂) (b : V₂ ≤ V₁) (z : N.val.obj (op V₂)),
      resHom N b (resHom N a z) = z := fun a b z =>
    (resHom_resHom N b a z).trans ((ConcreteCategory.congr_hom (congrArg N.val.presheaf.map
      (Subsingleton.elim _ (𝟙 (op _)))) z).trans
        (ConcreteCategory.congr_hom (N.val.presheaf.map_id _) z))
  have hle : W' ≤ W ⊓ W' := le_inf h le_rfl
  exact ⟨fun a b hab => (h1 inf_le_right hle a).symm.trans ((congrArg (resHom N hle) hab).trans
      (h1 inf_le_right hle b)), fun y => ⟨resHom N hle y, h1 hle inf_le_right y⟩⟩

/-- The sections of an extension from `W` are those over the traces on `W`. -/
theorem bijective_map_extendFromOpen (V : Opens X) :
    Function.Bijective (((extendFromOpen W R).obj N).val.map
      (homOfLE (inf_le_left : V ⊓ W ≤ V)).op) := by
  have h1 : ∀ {V₁ V₂ : Opens X} (a : V₁ ≤ V₂) (b : V₂ ≤ V₁) (z : N.val.obj (op V₂)),
      resHom N b (resHom N a z) = z := fun a b z =>
    (resHom_resHom N b a z).trans ((ConcreteCategory.congr_hom (congrArg N.val.presheaf.map
      (Subsingleton.elim _ (𝟙 (op _)))) z).trans
        (ConcreteCategory.congr_hom (N.val.presheaf.map_id _) z))
  have hle : W ⊓ V ≤ W ⊓ (V ⊓ W) := le_inf inf_le_left (le_inf inf_le_right inf_le_left)
  exact ⟨fun a b hab => (h1 (inf_le_inf_left W inf_le_left) hle a).symm.trans
      ((congrArg (resHom N hle) hab).trans (h1 (inf_le_inf_left W inf_le_left) hle b)),
    fun y => ⟨resHom N hle y, h1 hle (inf_le_inf_left W inf_le_left) y⟩⟩

/-- **Maps into an extension from `W` only see `W`**: composition with a map bijective on the
sections inside `W` is bijective on them. -/
theorem bijective_comp_into_extendFromOpen (f : A ⟶ B)
    (hf : ∀ W' ≤ W, Function.Bijective (f.val.app (op W'))) :
    Function.Bijective fun g : B ⟶ (extendFromOpen W R).obj N => f ≫ g := by
  have : IsIso (f.over W) := SheafOfModules.isIso_over_of_bijective _ fun V hV => hf V hV
  refine ⟨fun g g' h => ?_, fun a => ?_⟩
  · refine (SheafOfModules.bijective_overFunctor_map bijective_map_extendFromOpen).1 ?_
    exact (cancel_epi (f.over W)).1 (congrArg (fun q => SheafOfModules.Hom.over q W) h)
  · obtain ⟨g, hg⟩ := SheafOfModules.exists_over_map_eq bijective_map_extendFromOpen
      (inv (f.over W) ≫ a.over W)
    refine ⟨g, (SheafOfModules.bijective_overFunctor_map bijective_map_extendFromOpen).1 ?_⟩
    change f.over W ≫ g.over W = a.over W
    rw [hg, IsIso.hom_inv_id_assoc]

/-- A map bijective on the sections inside `W` becomes invertible on restriction to `W`. -/
theorem isIso_restrictModules_map (f : A ⟶ B)
    (hf : ∀ W' ≤ W, Function.Bijective (f.val.app (op W'))) :
    IsIso ((restrictModules W R).map f) := by
  let G := SheafOfModules.forget (restrictSheafRing W R) ⋙ PresheafOfModules.toPresheaf _
  have : ∀ V, IsIso ((G.map ((restrictModules W R).map f)).app V) := fun V =>
    (ConcreteCategory.isIso_iff_bijective _).2 (hf ((openImage W).obj V.unop) (by
      rintro x ⟨y, -, rfl⟩
      exact y.2))
  have : IsIso (G.map ((restrictModules W R).map f)) := NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso _ G

/-- A map into an extension from `W` bijective on the sections inside `W` is one of extensions. -/
theorem exists_iso_comp_eq_of_bijective (f : A ⟶ (extendFromOpen W R).obj N)
    (hf : ∀ W' ≤ W, Function.Bijective (f.val.app (op W'))) :
    ∃ κ : (extendFromOpen W R).obj A ≅ (extendFromOpen W R).obj N,
      (extendFromOpenUnit W R).app A ≫ κ.hom = f := by
  have hu : ∀ W' ≤ W, Function.Bijective (((extendFromOpenUnit W R).app A).val.app (op W')) :=
    fun W' h => bijective_extendFromOpenUnit_app_of_le h
  obtain ⟨κ, hκ⟩ := (bijective_comp_into_extendFromOpen _ hu).2 f
  obtain ⟨μ, hμ⟩ := (bijective_comp_into_extendFromOpen f hf).2 ((extendFromOpenUnit W R).app A)
  dsimp only at hκ hμ
  exact ⟨⟨κ, μ, (bijective_comp_into_extendFromOpen _ hu).1 (by simp [reassoc_of% hκ, hμ]),
    (bijective_comp_into_extendFromOpen f hf).1 (by simp [reassoc_of% hμ, hκ])⟩, hκ⟩

/-- Restriction of an extension to a smaller one is bijective on the sections inside an open
whose trace on the larger lies in the smaller. -/
theorem bijective_extendFromOpenMap_app {D D' : Opens X} (h : D' ≤ D) {W' : Opens X}
    (hW : D ⊓ W' ≤ D') :
    Function.Bijective (((extendFromOpenMap R h).app N).val.app (op W')) := by
  have h1 : ∀ {V₁ V₂ : Opens X} (a : V₁ ≤ V₂) (b : V₂ ≤ V₁) (z : N.val.obj (op V₂)),
      resHom N b (resHom N a z) = z := fun a b z =>
    (resHom_resHom N b a z).trans ((ConcreteCategory.congr_hom (congrArg N.val.presheaf.map
      (Subsingleton.elim _ (𝟙 (op _)))) z).trans
        (ConcreteCategory.congr_hom (N.val.presheaf.map_id _) z))
  have hle : D ⊓ W' ≤ D' ⊓ W' := le_inf hW inf_le_right
  exact ⟨fun a b hab => (h1 (inf_le_inf_right W' h) hle a).symm.trans
      ((congrArg (resHom N hle) hab).trans (h1 (inf_le_inf_right W' h) hle b)),
    fun y => ⟨resHom N hle y, h1 hle (inf_le_inf_right W' h) y⟩⟩

/-- Restrictions of extensions compose. -/
theorem extendFromOpenMap_comp {D D' D'' : Opens X} (h : D' ≤ D) (h' : D'' ≤ D') :
    (extendFromOpenMap R h).app N ≫ (extendFromOpenMap R h').app N =
      (extendFromOpenMap R (h'.trans h)).app N :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext <|
    LinearMap.ext fun x =>
      resHom_resHom N (inf_le_inf_right W.unop h') (inf_le_inf_right W.unop h) x

end Extension

section Glue

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteProducts C] [HasKernels C]
  {ι : Type} [Finite ι] {E : ι → C} {E₂ : ι → ι → C} (r : ∀ i j, E i ⟶ E₂ i j)
  (v : ∀ i j, E j ⟶ E₂ i j)

/-- The differences of two restrictions of the members of a family to the pairs. -/
private def pairDifference : (∏ᶜ E) ⟶ ∏ᶜ fun p : ι × ι => E₂ p.1 p.2 :=
  Pi.lift fun p => Pi.π E p.1 ≫ r p.1 p.2 - Pi.π E p.2 ≫ v p.1 p.2

omit [HasKernels C] in
private theorem pairDifference_π (i j : ι) :
    pairDifference r v ≫ Pi.π (fun p : ι × ι => E₂ p.1 p.2) (i, j) =
      Pi.π E i ≫ r i j - Pi.π E j ≫ v i j :=
  Pi.lift_π _ _

/-- A member of the glued object. -/
private def gluedπ (i : ι) : kernel (pairDifference r v) ⟶ E i :=
  kernel.ι _ ≫ Pi.π E i

private theorem gluedπ_comp (i j : ι) : gluedπ r v i ≫ r i j = gluedπ r v j ≫ v i j := by
  have h := congrArg (fun q => q ≫ Pi.π (fun p : ι × ι => E₂ p.1 p.2) (i, j))
    (kernel.condition (pairDifference r v))
  simpa only [Category.assoc, pairDifference_π, zero_comp, Preadditive.comp_sub, sub_eq_zero,
    gluedπ] using h

/-- **The glued object is over a member that member.** -/
private theorem isIso_map_gluedπ {D : Type*} [Category* D] [Preadditive D] [HasFiniteProducts D]
    [HasKernels D] (ρ : C ⥤ D) [ρ.Additive] [PreservesFiniteLimits ρ] (k : ι) {G : ι → ι → C}
    (hv : ∀ i, IsIso (ρ.map (v k i))) (hk : r k k = v k k) (z : ∀ i j, E₂ i j ⟶ G i j)
    (hz : ∀ i j, IsIso (ρ.map (z i j))) (a : ∀ i j, E₂ k i ⟶ G i j) (b : ∀ i j, E₂ k j ⟶ G i j)
    (ha : ∀ i j, r i j ≫ z i j = v k i ≫ a i j) (hb : ∀ i j, v i j ≫ z i j = v k j ≫ b i j)
    (hab : ∀ i j, r k i ≫ a i j = r k j ≫ b i j) : IsIso (ρ.map (gluedπ r v k)) := by
  obtain ⟨s, hs⟩ : ∃ s : ∀ i, ρ.obj (E k) ⟶ ρ.obj (E i),
      ∀ i, s i ≫ ρ.map (v k i) = ρ.map (r k i) :=
    ⟨fun i => ρ.map (r k i) ≫ inv (ρ.map (v k i)), fun i => by simp⟩
  have hsk : s k = 𝟙 _ := by rw [← cancel_mono (ρ.map (v k k)), hs, hk, Category.id_comp]
  have hπs : ∀ i, ρ.map (gluedπ r v k) ≫ s i = ρ.map (gluedπ r v i) := fun i => by
    rw [← cancel_mono (ρ.map (v k i)), Category.assoc, hs, ← ρ.map_comp, ← ρ.map_comp,
      gluedπ_comp]
  let pc := PreservesProduct.iso ρ E
  let σ₁ : ρ.obj (E k) ⟶ ρ.obj (∏ᶜ E) := Pi.lift s ≫ pc.inv
  have hσ₁ : ∀ i, σ₁ ≫ ρ.map (Pi.π E i) = s i := fun i => by
    have h : pc.inv ≫ ρ.map (Pi.π E i) = Pi.π (fun j => ρ.obj (E j)) i :=
      (Iso.inv_comp_eq _).2 (piComparison_comp_π ρ E i).symm
    rw [show σ₁ = Pi.lift s ≫ pc.inv from rfl, Category.assoc, h, Pi.lift_π]
  have hz' : ∀ i j, s i ≫ ρ.map (r i j) = s j ≫ ρ.map (v i j) := fun i j => by
    rw [← cancel_mono (ρ.map (z i j)), Category.assoc, ← ρ.map_comp, ha, ρ.map_comp,
      reassoc_of% hs, ← ρ.map_comp, hab, ρ.map_comp, ← hs, Category.assoc, ← ρ.map_comp, ← hb,
      ρ.map_comp, Category.assoc]
  have hσd : σ₁ ≫ ρ.map (pairDifference r v) = 0 := by
    rw [← cancel_mono (PreservesProduct.iso ρ fun p : ι × ι => E₂ p.1 p.2).hom]
    refine Pi.hom_ext _ _ fun p => ?_
    simp only [PreservesProduct.iso_hom, Category.assoc, zero_comp, piComparison_comp_π]
    rw [← ρ.map_comp, pairDifference_π, ρ.map_sub, ρ.map_comp, ρ.map_comp, Preadditive.comp_sub,
      reassoc_of% hσ₁, reassoc_of% hσ₁, sub_eq_zero, hz']
  let pk := PreservesKernel.iso ρ (pairDifference r v)
  let σ : ρ.obj (E k) ⟶ ρ.obj (kernel (pairDifference r v)) :=
    kernel.lift (ρ.map (pairDifference r v)) σ₁ hσd ≫ pk.inv
  have hσι : σ ≫ ρ.map (kernel.ι (pairDifference r v)) = σ₁ := by simp [σ, pk]
  refine ⟨σ, ?_, ?_⟩
  · rw [← cancel_mono pk.hom]
    refine equalizer.hom_ext ?_
    simp only [pk, PreservesKernel.iso_hom, Category.assoc, kernelComparison_comp_ι,
      Category.id_comp, hσι]
    rw [← cancel_mono pc.hom]
    refine Pi.hom_ext _ _ fun i => ?_
    simp only [pc, PreservesProduct.iso_hom, Category.assoc, piComparison_comp_π, hσ₁]
    rw [hπs, ← ρ.map_comp]
    rfl
  · rw [show gluedπ r v k = kernel.ι _ ≫ Pi.π E k from rfl, ρ.map_comp, reassoc_of% hσι, hσ₁, hsk]

end Glue

variable {X Y : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (L : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S) (P : ObjectProperty (SheafOfModules.{u} R))
  (F : Opens X → Opens Y) (𝒱 : Opens X → Prop)

section Comparison

variable {L P F 𝒱}
  (hiso : ∀ V N, 𝒱 V → P N → ∀ W' ≤ F V,
    Function.Bijective ((L.map ((extendFromOpenUnit V R).app N)).val.app (op W')))
  (hbij : ∀ V M N, 𝒱 V → P M → P N → Function.Bijective fun h : M ⟶ (extendFromOpen V R).obj N =>
    L.map h ≫ (extendFromOpenUnit (F V) S).app (L.obj ((extendFromOpen V R).obj N)))
  {N : SheafOfModules.{u} S} {U : Opens X} {T : SheafOfModules.{u} R} (hT : P T)
  (a : L.obj T ⟶ (extendFromOpen (F U) S).obj N)
  (ha : ∀ W' ≤ F U, Function.Bijective (a.val.app (op W')))
  (hF : Monotone F)

include hiso hbij hT ha hF

/-- A local lift compares the maps into its extensions with the maps of images. -/
theorem exists_comparison {V : Opens X} (hV : 𝒱 V) (hVU : V ≤ U) :
    ∃ c : L.obj ((extendFromOpen V R).obj T) ⟶ (extendFromOpen (F V) S).obj N,
      L.map ((extendFromOpenUnit V R).app T) ≫ c =
        a ≫ (extendFromOpenMap S (hF hVU)).app N ∧
      ∀ M, P M → Function.Bijective fun h : M ⟶ (extendFromOpen V R).obj T => L.map h ≫ c := by
  let Lu := L.map ((extendFromOpenUnit V R).app T)
  let a' := a ≫ (extendFromOpenMap S (hF hVU)).app N
  obtain ⟨c, hc⟩ := (bijective_comp_into_extendFromOpen Lu (hiso V T hV hT)).2 a'
  dsimp only at hc
  have hcb : ∀ W' ≤ F V, Function.Bijective (c.val.app (op W')) := fun W' hW' => by
    have h₁ : Function.Bijective (a'.val.app (op W')) :=
      (bijective_extendFromOpenMap_app (hF hVU)
        ((inf_le_right : F U ⊓ W' ≤ W').trans hW')).comp (ha W' (hW'.trans (hF hVU)))
    rw [← hc] at h₁
    exact (Function.Bijective.of_comp_iff _ (hiso V T hV hT W' hW')).1 h₁
  obtain ⟨κ, hκ⟩ := exists_iso_comp_eq_of_bijective c hcb
  refine ⟨c, hc, fun M hM => ?_⟩
  have e : (fun h : M ⟶ (extendFromOpen V R).obj T => L.map h ≫ c) = fun h =>
      (L.map h ≫ (extendFromOpenUnit (F V) S).app _) ≫ κ.hom :=
    funext fun h => by rw [Category.assoc, hκ]
  rw [e]
  exact κ.homToEquiv.bijective.comp (hbij V M T hV hM hT)

end Comparison

variable {ι : Type} [Fintype ι] (U : ι → Opens X)

/-- **The image of a functor fully faithful on a cover is local.** -/
theorem exists_iso_of_local_essImage (hFmono : Monotone F)
    (hFU : ⨆ i, F (U i) = ⊤) (hFinf : ∀ V V', F (V ⊓ V') = F V ⊓ F V')
    (h𝒱 : ∀ i, 𝒱 (U i)) (h𝒱inf : ∀ V V', 𝒱 V → 𝒱 V' → 𝒱 (V ⊓ V'))
    (hP : ∀ V N, 𝒱 V → P N → P ((extendFromOpen V R).obj N))
    (hPprod : ∀ A : ι → SheafOfModules.{u} R, (∀ i, P (A i)) → P (∏ᶜ A))
    (hPprod₂ : ∀ A : ι × ι → SheafOfModules.{u} R, (∀ i, P (A i)) → P (∏ᶜ A))
    (hPker : ∀ {A B : SheafOfModules.{u} R} (f : A ⟶ B), P A → P B → P (kernel f))
    (hiso : ∀ V (M N : SheafOfModules.{u} R) (f : M ⟶ N), 𝒱 V → P M → P N →
      (∀ V' ≤ V, Function.Bijective (f.val.app (op V'))) →
        ∀ W' ≤ F V, Function.Bijective ((L.map f).val.app (op W')))
    (hbij : ∀ V M N, 𝒱 V → P M → P N → Function.Bijective fun h : M ⟶ (extendFromOpen V R).obj N =>
      L.map h ≫ (extendFromOpenUnit (F V) S).app (L.obj ((extendFromOpen V R).obj N)))
    {N : SheafOfModules.{u} S} (T : ι → SheafOfModules.{u} R) (hT : ∀ i, P (T i))
    (a : ∀ i, L.obj (T i) ⟶ (extendFromOpen (F (U i)) S).obj N)
    (ha : ∀ i, ∀ W' ≤ F (U i), Function.Bijective ((a i).val.app (op W'))) :
    ∃ T₀, P T₀ ∧ Nonempty (L.obj T₀ ≅ N) := by
  classical
  have hisoU : ∀ V N, 𝒱 V → P N → ∀ W' ≤ F V,
      Function.Bijective ((L.map ((extendFromOpenUnit V R).app N)).val.app (op W')) :=
    fun V N hV hN => hiso V _ _ _ hV hN (hP V N hV hN) fun V' h =>
      bijective_extendFromOpenUnit_app_of_le h
  -- the comparisons on the opens inside a member, compatible with restriction
  have hex := fun i {V : Opens X} (hV : 𝒱 V) (hVU : V ≤ U i) =>
    exists_comparison hisoU hbij (hT i) (a i) (ha i) hFmono hV hVU
  choose c hc hcb using hex
  have hres : ∀ i {V V' : Opens X} (hV : 𝒱 V) (hV' : 𝒱 V') (hVU : V ≤ U i) (hle : V' ≤ V),
      c i hV hVU ≫ (extendFromOpenMap S (hFmono hle)).app N =
        L.map ((extendFromOpenMap R hle).app (T i)) ≫ c i hV' (hle.trans hVU) := by
    intro i V V' hV hV' hVU hle
    refine (bijective_comp_into_extendFromOpen (L.map ((extendFromOpenUnit V R).app (T i)))
      fun W' hW' => hisoU V (T i) hV (hT i) W' (hW'.trans (hFmono hle))).1 ?_
    dsimp only
    rw [reassoc_of% hc i hV hVU, extendFromOpenMap_comp, ← Category.assoc, ← L.map_comp,
      extendFromOpenUnit_comp_map, hc i hV' (hle.trans hVU)]
  -- the transition maps
  have ht : ∀ i j {V : Opens X} (hV : 𝒱 V) (hi : V ≤ U i) (hj : V ≤ U j),
      ∃ t : (extendFromOpen V R).obj (T i) ⟶ (extendFromOpen V R).obj (T j),
        L.map t ≫ c j hV hj = c i hV hi := fun i j V hV hi hj =>
    (hcb j hV hj _ (hP V (T i) hV (hT i))).2 (c i hV hi)
  choose t ht using ht
  have htres : ∀ i j {V V' : Opens X} (hV : 𝒱 V) (hV' : 𝒱 V') (hi : V ≤ U i) (hj : V ≤ U j)
      (hle : V' ≤ V), t i j hV hi hj ≫ (extendFromOpenMap R hle).app (T j) =
        (extendFromOpenMap R hle).app (T i) ≫ t i j hV' (hle.trans hi) (hle.trans hj) := by
    intro i j V V' hV hV' hi hj hle
    refine (hcb j hV' (hle.trans hj) _ (hP V (T i) hV (hT i))).1 ?_
    dsimp only
    rw [L.map_comp, L.map_comp, Category.assoc, Category.assoc, ← hres j hV hV' hj hle, ht,
      ← Category.assoc, ht, hres i hV hV' hi hle]
  have htcomp : ∀ i j l {V : Opens X} (hV : 𝒱 V) (hi : V ≤ U i) (hj : V ≤ U j) (hl : V ≤ U l),
      t i j hV hi hj ≫ t j l hV hj hl = t i l hV hi hl := fun i j l V hV hi hj hl =>
    (hcb l hV hl _ (hP V (T i) hV (hT i))).1 (by
      dsimp only
      rw [L.map_comp, Category.assoc, ht, ht, ht])
  have htself : ∀ i {V : Opens X} (hV : 𝒱 V) (hi : V ≤ U i), t i i hV hi hi = 𝟙 _ :=
    fun i V hV hi => (hcb i hV hi _ (hP V (T i) hV (hT i))).1 (by
      dsimp only
      rw [ht, L.map_id, Category.id_comp])
  -- the glued module
  have h₂ : ∀ i j, 𝒱 (U i ⊓ U j) := fun i j => h𝒱inf _ _ (h𝒱 i) (h𝒱 j)
  let E₁ : ι → SheafOfModules.{u} R := fun i => (extendFromOpen (U i) R).obj (T i)
  let E₂ : ι → ι → SheafOfModules.{u} R := fun i j => (extendFromOpen (U i ⊓ U j) R).obj (T j)
  let r : ∀ i j, E₁ i ⟶ E₂ i j := fun i j =>
    (extendFromOpenMap R inf_le_left).app (T i) ≫ t i j (h₂ i j) inf_le_left inf_le_right
  let v : ∀ i j, E₁ j ⟶ E₂ i j := fun i j => (extendFromOpenMap R inf_le_right).app (T j)
  let T₀ := kernel (pairDifference r v)
  have hP₁ : ∀ i, P (E₁ i) := fun i => hP _ _ (h𝒱 i) (hT i)
  have hT₀ : P T₀ := hPker _ (hPprod E₁ hP₁) (hPprod₂ _ fun p => hP _ _ (h₂ p.1 p.2) (hT p.2))
  let π : ∀ i, T₀ ⟶ E₁ i := gluedπ r v
  have hπ : ∀ i j, π i ≫ r i j = π j ≫ v i j := gluedπ_comp r v
  -- over a member it is the given module
  have hπiso : ∀ k, IsIso ((restrictModules (U k) R).map (π k)) := by
    intro k
    have := Functor.additive_of_preserves_binary_products (restrictModules (U k) R)
    have hm : ∀ {D D' : Opens X} (h : D' ≤ D) (M : SheafOfModules.{u} R), D ⊓ U k ≤ D' →
        IsIso ((restrictModules (U k) R).map ((extendFromOpenMap R h).app M)) := fun h M hD =>
      isIso_restrictModules_map _ fun W' hW' =>
        bijective_extendFromOpenMap_app h ((inf_le_inf_left _ hW').trans hD)
    -- compare on the triple intersections
    have hV₃ : ∀ i j, 𝒱 ((U k ⊓ U i) ⊓ U j) := fun i j => h𝒱inf _ _ (h₂ k i) (h𝒱 j)
    have hki : ∀ i j, (U k ⊓ U i) ⊓ U j ≤ U k ⊓ U i := fun i j => inf_le_left
    have hij : ∀ i j, (U k ⊓ U i) ⊓ U j ≤ U i ⊓ U j := fun i j =>
      le_inf (inf_le_left.trans inf_le_right) inf_le_right
    have hkj : ∀ i j, (U k ⊓ U i) ⊓ U j ≤ U k ⊓ U j := fun i j =>
      le_inf (inf_le_left.trans inf_le_left) inf_le_right
    refine isIso_map_gluedπ r v (restrictModules (U k) R) k
      (G := fun i j => (extendFromOpen ((U k ⊓ U i) ⊓ U j) R).obj (T j))
      (fun i => hm _ _ (le_inf inf_le_right inf_le_left)) ?_
      (fun i j => (extendFromOpenMap R (hij i j)).app (T j))
      (fun i j => hm _ _ (le_inf (le_inf inf_le_right (inf_le_left.trans inf_le_left))
        (inf_le_left.trans inf_le_right)))
      (fun i j => (extendFromOpenMap R (hki i j)).app (T i) ≫
        t i j (hV₃ i j) ((hki i j).trans inf_le_right) inf_le_right)
      (fun i j => (extendFromOpenMap R (hkj i j)).app (T j)) (fun i j => ?_) (fun i j => ?_)
      fun i j => ?_
    · exact (congrArg _ (htself k (h₂ k k) inf_le_left)).trans (Category.comp_id _)
    · simp only [r, v, Category.assoc]
      rw [htres i j (h₂ i j) (hV₃ i j) inf_le_left inf_le_right (hij i j), ← Category.assoc,
        ← Category.assoc, extendFromOpenMap_comp, extendFromOpenMap_comp]
    · simp only [v, extendFromOpenMap_comp]
    · simp only [r, Category.assoc]
      rw [reassoc_of% htres k i (h₂ k i) (hV₃ i j) inf_le_left inf_le_right (hki i j),
        htres k j (h₂ k j) (hV₃ i j) inf_le_left inf_le_right (hkj i j), htcomp, ← Category.assoc,
        ← Category.assoc, extendFromOpenMap_comp, extendFromOpenMap_comp]
  have hπb : ∀ k, ∀ V' ≤ U k, Function.Bijective ((π k).val.app (op V')) := fun k V' hV' => by
    have := hπiso k
    have h := ConcreteCategory.bijective_of_isIso
      (((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map
        ((restrictModules (U k) R).map (π k))).app (op ((Opens.map (U k).inclusion').obj V')))
    have hV : (openImage (U k)).obj ((Opens.map (U k).inclusion').obj V') = V' :=
      (TopologicalSpace.Opens.functor_map_eq_inf (U k) V').trans (inf_eq_left.2 hV')
    change Function.Bijective ((π k).val.app
      (op ((openImage (U k)).obj ((Opens.map (U k).inclusion').obj V')))) at h
    rw [hV] at h
    exact h
  -- the maps to `N` glue
  let q : ∀ i, L.obj T₀ ⟶ (extendFromOpen (F (U i)) S).obj N := fun i =>
    L.map (π i) ≫ c i (h𝒱 i) le_rfl
  have hq : ∀ i j, q i ≫ (extendFromOpenMap S (inf_le_left : F (U i) ⊓ F (U j) ≤ F (U i))).app N =
      q j ≫ (extendFromOpenMap S (inf_le_right : F (U i) ⊓ F (U j) ≤ F (U j))).app N := by
    intro i j
    have key : L.map (π i) ≫ c i (h𝒱 i) le_rfl ≫
        (extendFromOpenMap S (hFmono inf_le_left)).app N =
        L.map (π j) ≫ c j (h𝒱 j) le_rfl ≫
          (extendFromOpenMap S (hFmono (inf_le_right : U i ⊓ U j ≤ U j))).app N := by
      rw [hres i (h𝒱 i) (h₂ i j) le_rfl inf_le_left,
        hres j (h𝒱 j) (h₂ i j) le_rfl inf_le_right, ← L.map_comp_assoc, ← L.map_comp_assoc,
        ← hπ i j, ← ht i j (h₂ i j) inf_le_left inf_le_right]
      simp only [r, L.map_comp, Category.assoc]
    have he : F (U i) ⊓ F (U j) ≤ F (U i ⊓ U j) := (hFinf _ _).ge
    simpa only [q, Category.assoc, extendFromOpenMap_comp] using
      congrArg (fun φ => φ ≫ (extendFromOpenMap S he).app N) key
  obtain ⟨ε, hε⟩ := (existsUnique_comp_extendFromOpenUnit hFU q hq).exists
  have : IsIso ε := isIso_of_forall_isIso_restrictModules hFU ε fun i =>
    isIso_restrictModules_map ε fun W' hW' => by
      refine (Function.Bijective.of_comp_iff' (bijective_extendFromOpenUnit_app_of_le
        (N := N) hW') _).1 ?_
      have h₁ : Function.Bijective ((q i).val.app (op W')) := by
        have hLπ := hiso (U i) _ _ (π i) (h𝒱 i) hT₀ (hP₁ i) (hπb i) W' hW'
        have hLu := hisoU (U i) (T i) (h𝒱 i) (hT i) W' hW'
        have hci : Function.Bijective ((c i (h𝒱 i) le_rfl).val.app (op W')) := by
          refine (Function.Bijective.of_comp_iff _ hLu).1 ?_
          have h := congrArg (fun φ : L.obj (T i) ⟶ (extendFromOpen (F (U i)) S).obj N =>
            ⇑(φ.val.app (op W'))) (hc i (h𝒱 i) le_rfl)
          exact (congrArg Function.Bijective h).mpr
            ((bijective_extendFromOpenMap_app le_rfl inf_le_left).comp (ha i W' hW'))
        exact hci.comp hLπ
      exact (congrArg Function.Bijective
        (congrArg (fun φ : L.obj T₀ ⟶ (extendFromOpen (F (U i)) S).obj N =>
          ⇑(φ.val.app (op W'))) (hε i))).mpr h₁
  exact ⟨T₀, hT₀, ⟨asIso ε⟩⟩

end SatakePackage.LanglandsSatake

end
