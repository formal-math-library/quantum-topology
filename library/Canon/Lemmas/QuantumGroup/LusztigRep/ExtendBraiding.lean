/-
Lusztig's braiding extends from the objects of finite dimension to all of `Rep_q(G)`.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.LocallyFinite
import Canon.Lemmas.QuantumGroup.LusztigRep.PivotalElement
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiBraiding

/-!
# Lusztig's braiding on all of `Rep_q(G)`

Let `k` be a field in which `q` is not a root of unity, so that every finite set of vectors of
an object of `Rep_q(G)` lies in a subobject of finite dimension.

* `LusztigRep.finite_setOf_flipAction_apply_ne_zero`: only finitely many components of the
  quasi-R-matrix are nonzero on a given vector of `X ⊗ Y`.
* `LusztigRep.exists_braidedCategory`: if the objects of finite dimension carry Lusztig's
  braiding of `q^B`, so does `Rep_q(G)`; it restricts to the given one by uniqueness.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

namespace LusztigRep

section CommRing

variable {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  {X X' Y Y' : LusztigRep G k q}

/-- The action of the tensor square of the root-lattice quantum group is natural. -/
theorem map_flipAction (f : X ⟶ X') (g : Y ⟶ Y')
    (a : RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
      RestrictedUq (RootDatum.rootLattice G.cartan) k q) (t : X.V ⊗[k] Y.V) :
    TensorProduct.map f.1 g.1 (flipAction X Y a t) =
      flipAction X' Y' a (TensorProduct.map f.1 g.1 t) := by
  induction a using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul a b =>
    rw [flipAction_tmul, flipAction_tmul, TensorProduct.map_map, TensorProduct.map_map,
      f.2.1, g.2.1]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

end CommRing

section Field

variable {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

include hq

/-- Every vector of a tensor product comes from the tensor product of two subobjects of finite
dimension. -/
theorem exists_freeLusztigRep_tensor (X Y : LusztigRep G k q) (t : X.V ⊗[k] Y.V) :
    ∃ (X₀ Y₀ : FreeLusztigRep G k q) (f : X₀.obj ⟶ X) (g : Y₀.obj ⟶ Y),
      Function.Injective f.1 ∧ Function.Injective g.1 ∧
        t ∈ LinearMap.range (TensorProduct.map f.1 g.1) := by
  classical
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset t
  obtain ⟨X₀, f, hf, hX⟩ := exists_freeLusztigRep_hom hq X (S.image Prod.fst)
  obtain ⟨Y₀, g, hg, hY⟩ := exists_freeLusztigRep_hom hq Y (S.image Prod.snd)
  refine ⟨X₀, Y₀, f, g, hf, hg, Submodule.sum_mem _ fun p hp => ?_⟩
  obtain ⟨a, ha⟩ := hX p.1 (Finset.mem_image_of_mem _ hp)
  obtain ⟨b, hb⟩ := hY p.2 (Finset.mem_image_of_mem _ hp)
  exact ⟨a ⊗ₜ[k] b, by rw [TensorProduct.map_tmul, ha, hb]⟩

/-- The same for a tensor product of three objects. -/
theorem exists_freeLusztigRep_tensor₃ (X Y Z : LusztigRep G k q)
    (t : (X.V ⊗[k] Y.V) ⊗[k] Z.V) :
    ∃ (X₀ Y₀ Z₀ : FreeLusztigRep G k q) (f : X₀.obj ⟶ X) (g : Y₀.obj ⟶ Y) (h : Z₀.obj ⟶ Z),
      t ∈ LinearMap.range (TensorProduct.map (TensorProduct.map f.1 g.1) h.1) := by
  classical
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset t
  choose T hT using fun u : X.V ⊗[k] Y.V => TensorProduct.exists_finset u
  obtain ⟨X₀, f, -, hX⟩ :=
    exists_freeLusztigRep_hom hq X (S.biUnion fun p => (T p.1).image Prod.fst)
  obtain ⟨Y₀, g, -, hY⟩ :=
    exists_freeLusztigRep_hom hq Y (S.biUnion fun p => (T p.1).image Prod.snd)
  obtain ⟨Z₀, h, -, hZ⟩ := exists_freeLusztigRep_hom hq Z (S.image Prod.snd)
  refine ⟨X₀, Y₀, Z₀, f, g, h, Submodule.sum_mem _ fun p hp => ?_⟩
  obtain ⟨c, hc⟩ := hZ p.2 (Finset.mem_image_of_mem _ hp)
  have h1 : p.1 ∈ LinearMap.range (TensorProduct.map f.1 g.1) := by
    rw [hT p.1]
    refine Submodule.sum_mem _ fun r hr => ?_
    obtain ⟨a, ha⟩ := hX r.1 (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hr⟩)
    obtain ⟨b, hb⟩ := hY r.2 (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hr⟩)
    exact ⟨a ⊗ₜ[k] b, by rw [TensorProduct.map_tmul, ha, hb]⟩
  obtain ⟨s, hs⟩ := h1
  exact ⟨s ⊗ₜ[k] c, by rw [TensorProduct.map_tmul, hs, hc]⟩

variable {X X' Y Y' : LusztigRep G k q}
  {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
    RestrictedUq (RootDatum.rootLattice G.cartan) k q}
  (hΘ : RestrictedUq.IsQuasiRMatrix G.cartan k q Θ)

include hΘ

/-- **Only finitely many components of the quasi-R-matrix are nonzero on a vector.** -/
theorem finite_setOf_flipAction_apply_ne_zero (t : X.V ⊗[k] Y.V) :
    {ν | flipAction X Y (Θ ν) t ≠ 0}.Finite := by
  obtain ⟨X₀, Y₀, f, g, -, -, s, rfl⟩ := exists_freeLusztigRep_tensor hq X Y t
  refine (FreeLusztigRep.finite_setOf_flipAction_ne_zero X₀ Y₀ hΘ).subset fun ν hν h0 => hν ?_
  rw [← map_flipAction, h0, LinearMap.zero_apply, map_zero]

/-- The sum of the components of the quasi-R-matrix is natural. -/
theorem map_finsum_flipAction (f : X ⟶ X') (g : Y ⟶ Y') (t : X.V ⊗[k] Y.V) :
    TensorProduct.map f.1 g.1 (∑ᶠ ν, flipAction X Y (Θ ν) t) =
      ∑ᶠ ν, flipAction X' Y' (Θ ν) (TensorProduct.map f.1 g.1 t) := by
  rw [map_finsum _ (finite_setOf_flipAction_apply_ne_zero hq hΘ t)]
  exact finsum_congr fun ν => map_flipAction f g (Θ ν) t

omit hΘ

variable (D : RibbonDatum G k q)

/-- On every pair of objects the formula for the inverse of Lusztig's braiding is that of a
linear map. -/
theorem exists_isLusztigBraidingInvAt (hΘ : RestrictedUq.IsQuasiRMatrix G.cartan k q Θ)
    (X Y : LusztigRep G k q) : ∃ c, IsLusztigBraidingInvAt D Θ X Y c := by
  have hfin : ∀ t, (fun ν => flipAction X Y (Θ ν) t).HasFiniteSupport :=
    fun t => finite_setOf_flipAction_apply_ne_zero hq hΘ t
  obtain ⟨T, hT⟩ : ∃ T : Module.End k (X.V ⊗[k] Y.V),
      ∀ t, T t = ∑ᶠ ν, flipAction X Y (Θ ν) t :=
    ⟨{ toFun := fun t => ∑ᶠ ν, flipAction X Y (Θ ν) t
       map_add' := fun s t => by
         rw [← finsum_add_distrib (hfin s) (hfin t)]
         exact finsum_congr fun ν => map_add _ s t
       map_smul' := fun a t => by
         rw [RingHom.id_apply, smul_finsum' a (hfin t)]
         exact finsum_congr fun ν => map_smul _ a t }, fun _ => rfl⟩
  let χ : Λ → Λ → k := fun x y => (((D.bicharacter x y)⁻¹ : kˣ) : k)
  refine ⟨(T * bidegreeScale X Y χ) ∘ₗ (TensorProduct.comm k Y.V X.V).toLinearMap,
    fun x y v w hv hw => ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, Module.End.mul_apply,
    bidegreeScale_tmul χ hv hw, map_smul, hT]

section Natural

variable {D} {c : Y.V ⊗[k] X.V →ₗ[k] X.V ⊗[k] Y.V} {c' : Y'.V ⊗[k] X'.V →ₗ[k] X'.V ⊗[k] Y'.V}

/-- The maps given by the formula are natural in both objects. -/
theorem IsLusztigBraidingInvAt.natural (hΘ : RestrictedUq.IsQuasiRMatrix G.cartan k q Θ)
    (hc : IsLusztigBraidingInvAt D Θ X Y c) (hc' : IsLusztigBraidingInvAt D Θ X' Y' c')
    (f : X ⟶ X') (g : Y ⟶ Y') :
    c' ∘ₗ TensorProduct.map g.1 f.1 = TensorProduct.map f.1 g.1 ∘ₗ c := by
  refine tensor_linearMap_ext fun y x w hw v hv => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    hc' x y _ _ (f.2.2 x v hv) (g.2.2 y w hw), hc x y v w hv hw, map_smul,
    map_finsum_flipAction hq hΘ, TensorProduct.map_tmul]

end Natural

/-- **Lusztig's braiding extends from the objects of finite dimension to all of `Rep_q(G)`.** -/
theorem exists_braidedCategory [C : BraidedCategory (FreeLusztigRep G k q)]
    (hC : FreeLusztigRep.IsLusztigBraiding D) :
    ∃ B : BraidedCategory (LusztigRep G k q), @IsLusztigBraiding I _ Λ _ _ _ G k _ q D B := by
  classical
  obtain ⟨Θ, hΘ, hC⟩ := hC
  choose c hc using exists_isLusztigBraidingInvAt hq D hΘ
  -- on a vector of a subobject of finite dimension it is the given braiding
  have hfree : ∀ {X Y : LusztigRep G k q} (X₀ Y₀ : FreeLusztigRep G k q) (f : X₀.obj ⟶ X)
      (g : Y₀.obj ⟶ Y) (s : Y₀.obj.V ⊗[k] X₀.obj.V),
      c X Y (TensorProduct.map g.1 f.1 s) = TensorProduct.map f.1 g.1 ((β_ X₀ Y₀).inv.hom.1 s) :=
    fun X₀ Y₀ f g s => LinearMap.congr_fun
      (IsLusztigBraidingInvAt.natural hq hΘ (hC X₀ Y₀) (hc _ _) f g) s
  have hrep : ∀ X Y a, c X Y ∘ₗ (Y ⊗ X).ρ a = (X ⊗ Y).ρ a ∘ₗ c X Y := by
    intro X Y a
    refine LinearMap.ext fun t => ?_
    obtain ⟨Y₀, X₀, g, f, -, -, s, rfl⟩ := exists_freeLusztigRep_tensor hq Y X t
    have h1 := LinearMap.congr_fun ((g ⊗ₘ f).2.1 a) s
    have h2 := LinearMap.congr_fun ((β_ X₀ Y₀).inv.hom.2.1 a) s
    have h3 := LinearMap.congr_fun ((f ⊗ₘ g).2.1 a) ((β_ X₀ Y₀).inv.hom.1 s)
    change c X Y ((Y ⊗ X).ρ a (TensorProduct.map g.1 f.1 s)) =
      (X ⊗ Y).ρ a (c X Y (TensorProduct.map g.1 f.1 s))
    rw [hfree X₀ Y₀ f g s]
    exact (congrArg (c X Y) h1.symm).trans
      ((hfree X₀ Y₀ f g _).trans ((congrArg (TensorProduct.map f.1 g.1) h2).trans h3))
  have hmem : ∀ X Y : LusztigRep G k q, ∀ a, ∀ t ∈ (Y ⊗ X).weight a,
      c X Y t ∈ (X ⊗ Y).weight a := by
    intro X Y a t ht
    refine Submodule.tensorGrading_induction (p := fun t => c X Y t ∈ (X ⊗ Y).weight a) ?_
      (fun y x hyx w hw v hv => ?_) (fun s t hs ht => ?_) (fun r t ht => ?_) ht
    · rw [map_zero]
      exact zero_mem _
    · rw [hc X Y x y v w hv hw, ← hyx, add_comm y x]
      exact Submodule.smul_mem ((tensorObj X Y).weight (x + y)) _
        (finsum_induction (· ∈ (tensorObj X Y).weight (x + y)) (zero_mem _) (fun _ _ => add_mem)
        fun ν => (flipAction_apply_tmul X Y hΘ ν hv hw).1)
    · rw [map_add]
      exact add_mem hs ht
    · rw [map_smul]
      exact Submodule.smul_mem _ _ ht
  have hbij : ∀ X Y, Function.Bijective (c X Y) := by
    refine fun X Y => ⟨(injective_iff_map_eq_zero _).mpr fun t ht => ?_, fun t => ?_⟩
    · obtain ⟨Y₀, X₀, g, f, hg, hf, s, rfl⟩ := exists_freeLusztigRep_tensor hq Y X t
      obtain ⟨f', hf'⟩ := f.1.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
      obtain ⟨g', hg'⟩ := g.1.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
      have h0 := congrArg (TensorProduct.map f' g') ((hfree X₀ Y₀ f g s).symm.trans ht)
      have hinv : ∀ u, TensorProduct.map f' g' (TensorProduct.map f.1 g.1 u) = u := fun u => by
        rw [TensorProduct.map_map, hf', hg', TensorProduct.map_id, LinearMap.id_apply]
      replace h0 := (hinv _).symm.trans (h0.trans (map_zero _))
      have h1 : (β_ X₀ Y₀).hom.hom.1 ((β_ X₀ Y₀).inv.hom.1 s) = s :=
        congrArg (fun F : Y₀ ⊗ X₀ ⟶ Y₀ ⊗ X₀ => F.hom.1 s) (β_ X₀ Y₀).inv_hom_id
      rw [h0] at h1
      exact (congrArg (TensorProduct.map g.1 f.1)
        (h1.symm.trans (map_zero (β_ X₀ Y₀).hom.hom.1))).trans (map_zero _)
    · obtain ⟨X₀, Y₀, f, g, -, -, s, rfl⟩ := exists_freeLusztigRep_tensor hq X Y t
      refine ⟨TensorProduct.map g.1 f.1 ((β_ X₀ Y₀).hom.hom.1 s), (hfree X₀ Y₀ f g _).trans ?_⟩
      exact congrArg (TensorProduct.map f.1 g.1)
        (congrArg (fun F : X₀ ⊗ Y₀ ⟶ X₀ ⊗ Y₀ => F.hom.1 s) (β_ X₀ Y₀).hom_inv_id)
  let e : ∀ X Y : LusztigRep G k q, (X ⊗ Y : LusztigRep G k q) ≅ Y ⊗ X := fun X Y =>
    (isoOfLinearEquiv (X := Y ⊗ X) (Y := X ⊗ Y) (LinearEquiv.ofBijective (c X Y) (hbij X Y))
      (hrep X Y) (hmem X Y) fun x _ ht => symm_mem_weight _ _ (hmem X Y) ht).symm
  have hnat : ∀ {X X' Y Y' : LusztigRep G k q} (f : X ⟶ X') (g : Y ⟶ Y'),
      (f ⊗ₘ g) ≫ (e X' Y').hom = (e X Y).hom ≫ (g ⊗ₘ f) := fun {X X' Y Y'} f g => by
    have h : (g ⊗ₘ f) ≫ (e X' Y').inv = (e X Y).inv ≫ (f ⊗ₘ g) :=
      hom_ext (IsLusztigBraidingInvAt.natural hq hΘ (hc X Y) (hc X' Y') f g)
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have he : ∀ X₀ Y₀ : FreeLusztigRep G k q, (e X₀.obj Y₀.obj).hom = (β_ X₀ Y₀).hom.hom := by
    intro X₀ Y₀
    have h : (e X₀.obj Y₀.obj).inv = (β_ X₀ Y₀).inv.hom := hom_ext (LinearMap.ext fun s => by
      have h := hfree X₀ Y₀ (𝟙 X₀.obj) (𝟙 Y₀.obj) s
      exact ((congrArg (c X₀.obj Y₀.obj)
        (LinearMap.congr_fun TensorProduct.map_id s).symm).trans h).trans
          (LinearMap.congr_fun TensorProduct.map_id _))
    rw [← cancel_epi (e X₀.obj Y₀.obj).inv, Iso.inv_hom_id, h]
    exact (congrArg InducedCategory.Hom.hom (β_ X₀ Y₀).inv_hom_id).symm
  refine ⟨{ braiding := e
            braiding_naturality_right := fun X {Y Z} f => ?_
            braiding_naturality_left := fun {X Y} f Z => ?_
            hexagon_forward := fun X Y Z => hom_ext (LinearMap.ext fun t => ?_)
            hexagon_reverse := fun X Y Z => ?_ }, Θ, hΘ, fun X Y => hc X Y⟩
  · rw [← id_tensorHom, ← tensorHom_id]
    exact hnat (𝟙 X) f
  · rw [← id_tensorHom, ← tensorHom_id]
    exact hnat f (𝟙 Z)
  · obtain ⟨X₀, Y₀, Z₀, f, g, h, s, rfl⟩ := exists_freeLusztigRep_tensor₃ hq X Y Z t
    refine LinearMap.congr_fun (congrArg Subtype.val
      (?_ : ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ X Y Z).hom ≫ (e X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
        ((f ⊗ₘ g) ⊗ₘ h) ≫ (e X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (e X Z).hom)) s
    rw [associator_naturality_assoc, reassoc_of% hnat f (g ⊗ₘ h), associator_naturality,
      ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc, hnat, Category.comp_id,
      ← id_tensorHom, ← Category.id_comp h, ← MonoidalCategory.tensorHom_comp_tensorHom,
      tensorHom_id, Category.assoc, associator_naturality_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, hnat, ← Category.id_comp g,
      ← MonoidalCategory.tensorHom_comp_tensorHom, id_tensorHom, he, he]
    have h0 : (α_ X₀.obj Y₀.obj Z₀.obj).hom ≫ (β_ X₀ (Y₀ ⊗ Z₀)).hom.hom ≫
        (α_ Y₀.obj Z₀.obj X₀.obj).hom = (β_ X₀ Y₀).hom.hom ▷ Z₀.obj ≫
          (α_ Y₀.obj X₀.obj Z₀.obj).hom ≫ Y₀.obj ◁ (β_ X₀ Z₀).hom.hom :=
      congrArg InducedCategory.Hom.hom
        (BraidedCategory.hexagon_forward X₀ Y₀ Z₀)
    rw [show (e X₀.obj (Y₀.obj ⊗ Z₀.obj)).hom = (β_ X₀ (Y₀ ⊗ Z₀)).hom.hom from
      he X₀ (Y₀ ⊗ Z₀), reassoc_of% h0]
    simp only [Category.id_comp]
  · rw [← cancel_epi (α_ X Y Z).hom, Iso.hom_inv_id_assoc]
    refine hom_ext (LinearMap.ext fun t => ?_)
    obtain ⟨X₀, Y₀, Z₀, f, g, h, s, rfl⟩ := exists_freeLusztigRep_tensor₃ hq X Y Z t
    refine LinearMap.congr_fun (congrArg Subtype.val
      (?_ : ((f ⊗ₘ g) ⊗ₘ h) ≫ (e (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
        ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ X Y Z).hom ≫ X ◁ (e Y Z).hom ≫ (α_ X Z Y).inv ≫
          (e X Z).hom ▷ Y)) s
    rw [reassoc_of% hnat (f ⊗ₘ g) h, associator_inv_naturality, associator_naturality_assoc,
      ← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc, hnat, Category.comp_id,
      ← Category.id_comp f, ← MonoidalCategory.tensorHom_comp_tensorHom, id_tensorHom,
      Category.assoc, associator_inv_naturality_assoc, ← tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, hnat, ← Category.id_comp g,
      ← MonoidalCategory.tensorHom_comp_tensorHom, tensorHom_id, he, he]
    have h0 : (β_ (X₀ ⊗ Y₀) Z₀).hom.hom ≫ (α_ Z₀.obj X₀.obj Y₀.obj).inv =
        (α_ X₀.obj Y₀.obj Z₀.obj).hom ≫ X₀.obj ◁ (β_ Y₀ Z₀).hom.hom ≫
          (α_ X₀.obj Z₀.obj Y₀.obj).inv ≫ (β_ X₀ Z₀).hom.hom ▷ Y₀.obj :=
      congrArg InducedCategory.Hom.hom
        ((Iso.inv_comp_eq _).mp (BraidedCategory.hexagon_reverse X₀ Y₀ Z₀))
    rw [show (e (X₀.obj ⊗ Y₀.obj) Z₀.obj).hom = (β_ (X₀ ⊗ Y₀) Z₀).hom.hom from
      he (X₀ ⊗ Y₀) Z₀, reassoc_of% h0]
    simp only [Category.id_comp]

end Field

end LusztigRep

end QuantumGroup

end
