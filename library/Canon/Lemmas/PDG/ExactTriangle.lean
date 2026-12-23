import Canon.Algebra.PDG.Triangle
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.AdjoinRoot

/-!
# Exact triangles of p-DG modules by push-outs

Let `H = k[∂] / ∂ ^ p`.  A standard triangle of the homotopy category is `M → N → C → M[1]`, where
`C` is the push-out of a morphism `u : M → N` and of the embedding `M → H ⊗ M`; an exact triangle
of the homotopy category is one isomorphic to a standard one, and an exact triangle of the derived
category is one isomorphic to the image of such a triangle.  This is the notion
`PDG.IsExactTriple`, which is defined by cones.

## Main results

* `PDG.Mod.exists_linearEquiv_cone_id`: the cone of the identity is `H ⊗ M`.
* `PDG.Mod.isPushout_cone`: the cone of `u` is the push-out.
* `PDG.isExactTriple_iff`: the two notions of exact triangles agree.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ} [Fact p.Prime] [CharP k p]
  {M N : Mod A}

namespace Mod

open Polynomial AdjoinRoot in
/-- **The cone of the identity is `H ⊗ M`**, with `∂ ^ i ⊗ m` in the degree of `m` lowered by
`(p - 1 - i) δ`. -/
theorem exists_linearEquiv_cone_id (M : Mod A) :
    ∃ e : (cone (𝟙 M)).carrier ≃ₗ[A.carrier] M.carrier ⊗[k] AdjoinRoot (X ^ p : k[X]),
      (∀ m, e ((coneIncl (𝟙 M)).toLinearMap m) = m ⊗ₜ[k] (root (X ^ p : k[X]) ^ (p - 1))) ∧
      (∀ x, e ((cone (𝟙 M)).d x) =
        M.d.rTensor _ (e x) + (LinearMap.mulLeft k (root (X ^ p : k[X]))).lTensor _ (e x)) ∧
      ∀ i < p, ∀ j, ∀ m ∈ M.grading j, ∃ x ∈ (cone (𝟙 M)).grading (j - ((p : ℤ) - 1 - i) * δ),
        e x = m ⊗ₜ[k] (root (X ^ p : k[X]) ^ i) := by
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have : Nontrivial k := CharP.nontrivial_of_char_ne_one hp.ne'
  let r := root (X ^ p : k[X])
  let b : Module.Basis (Fin p) k (AdjoinRoot (X ^ p : k[X])) :=
    (powerBasis' (monic_X_pow p)).basis.reindex (finCongr (natDegree_X_pow p))
  have hb : ∀ i, b i = r ^ (i : ℕ) := fun i => by
    rw [Module.Basis.reindex_apply, PowerBasis.coe_basis]
    rfl
  let t (j : ℕ) : M.carrier →ₗ[A.carrier] M.carrier ⊗[k] AdjoinRoot (X ^ p : k[X]) :=
    (AlgebraTensorModule.mk k A.carrier M.carrier _).flip (r ^ j)
  let ψ : M.carrier × (Fin (p - 1) → M.carrier) →ₗ[A.carrier]
      M.carrier ⊗[k] AdjoinRoot (X ^ p : k[X]) :=
    (t (p - 1)).coprod (∑ i : Fin (p - 1), (t i).comp (LinearMap.proj i))
  have hψ (x : M.carrier × (Fin (p - 1) → M.carrier)) :
      ψ x = x.1 ⊗ₜ (r ^ (p - 1)) + ∑ i : Fin (p - 1), x.2 i ⊗ₜ (r ^ (i : ℕ)) := by
    simp [ψ, t, LinearMap.sum_apply]
  have hlast (m : M.carrier) : ψ (m, 0) = m ⊗ₜ (r ^ (p - 1)) := by simp [hψ]
  have hsingle (i : Fin (p - 1)) (m : M.carrier) : ψ (0, Pi.single i m) = m ⊗ₜ (r ^ (i : ℕ)) := by
    rw [hψ, zero_tmul, zero_add, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · exact fun h => absurd (Finset.mem_univ i) h
  have hrepr (m : M.carrier) (i : ℕ) (hi : i < p) (j : Fin p) :
      TensorProduct.equivFinsuppOfBasisRight b (m ⊗ₜ (r ^ i)) j = if i = j then m else 0 := by
    rw [equivFinsuppOfBasisRight_apply_tmul_apply, show r ^ i = b ⟨i, hi⟩ from (hb ⟨i, hi⟩).symm,
      b.repr_self, Finsupp.single_apply]
    simp [Fin.ext_iff, eq_comm]
  have hinj : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).2 fun x hx => ?_
    rw [hψ] at hx
    have h (j : Fin p) := congrArg (fun y => TensorProduct.equivFinsuppOfBasisRight b y j) hx
    simp only [map_add, map_sum, Finsupp.add_apply, Finsupp.finsetSum_apply, map_zero,
      Finsupp.zero_apply] at h
    have hi (i : Fin (p - 1)) : (i : ℕ) < p := by omega
    simp only [hrepr _ _ (show p - 1 < p by omega), hrepr _ _ (hi _)] at h
    refine Prod.ext ?_ (funext fun i => ?_)
    · have := h ⟨p - 1, by omega⟩
      rw [if_pos rfl, Finset.sum_eq_zero fun i _ => if_neg (by simp; omega), add_zero] at this
      exact this
    · have := h ⟨i, hi i⟩
      rw [if_neg (by simp; omega), zero_add, Finset.sum_eq_single i (fun j _ hj => if_neg (by
        simpa [Fin.ext_iff] using hj)) fun h => absurd (Finset.mem_univ i) h, if_pos rfl] at this
      exact this
  have hsurj : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro y -
    have hmem (m : M.carrier) (j : Fin p) : m ⊗ₜ[k] b j ∈ LinearMap.range ψ := by
      rw [hb]
      by_cases hj : (j : ℕ) < p - 1
      · exact ⟨_, hsingle ⟨j, hj⟩ m⟩
      · exact ⟨_, (hlast m).trans (by rw [show p - 1 = (j : ℕ) by omega])⟩
    induction y with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | tmul m h =>
      rw [← b.sum_repr h, tmul_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [tmul_smul, smul_tmul']
      exact hmem _ j
  have hstep (i : Fin (p - 1)) (m : M.carrier) :
      ψ (coneStep (𝟙 M) (0, Pi.single i m)) = m ⊗ₜ (r ^ (i + 1 : ℕ)) := by
    have e₁ : (coneStep (𝟙 M) (0, Pi.single i m)).1 = if i.val + 1 = p - 1 then m else 0 := by
      refine (Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h).trans
        ?_
      · simp [Pi.single_eq_of_ne hj]
      · simp
    by_cases hi : i.val + 1 = p - 1
    · have e₂ : coneStep (𝟙 M) (0, Pi.single i m) = (m, 0) := by
        refine Prod.ext (e₁.trans (if_pos hi)) (funext fun l => ?_)
        change (if _ : (l : ℕ) = 0 then 0 else
          (Pi.single i m : Fin (p - 1) → M.carrier) ⟨l - 1, _⟩) = 0
        simp only [Pi.single_apply, Fin.ext_iff]
        split_ifs <;> first | rfl | omega
      rw [e₂, hlast, hi]
    · have e₂ : coneStep (𝟙 M) (0, Pi.single i m) = (0, Pi.single ⟨i + 1, by omega⟩ m) := by
        refine Prod.ext (e₁.trans (if_neg hi)) (funext fun l => ?_)
        change (if _ : (l : ℕ) = 0 then 0 else
          (Pi.single i m : Fin (p - 1) → M.carrier) ⟨l - 1, _⟩) = _
        simp only [Pi.single_apply, Fin.ext_iff]
        split_ifs <;> first | rfl | omega
      rw [e₂, hsingle]
  have hr : r ^ p = 0 := by
    rw [show r = AdjoinRoot.mk _ X from mk_X.symm, ← map_pow, mk_self]
  refine ⟨LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩, fun m => hlast m, fun x => ?_,
    fun i hi j m hm => ?_⟩
  · refine LinearMap.congr_fun (f := (ψ.restrictScalars k).comp (coneDiag M M + coneStep (𝟙 M)))
      (g := (M.d.rTensor _ + (LinearMap.mulLeft k r).lTensor _).comp (ψ.restrictScalars k)) ?_ x
    refine LinearMap.prod_ext (LinearMap.ext fun n => ?_) (LinearMap.pi_ext fun i m => ?_)
    · change ψ (coneDiag M M (n, 0) + coneStep (𝟙 M) (n, 0)) =
        M.d.rTensor _ (ψ (n, 0)) + (LinearMap.mulLeft k r).lTensor _ (ψ (n, 0))
      have e₁ : coneDiag M M (n, 0) = (M.d n, 0) := Prod.ext rfl (funext fun _ => M.d.map_zero)
      have e₂ : coneStep (𝟙 M) (n, 0) = 0 := by
        refine Prod.ext ?_ (funext fun i => ?_)
        · change (∑ i : Fin (p - 1), if i.val + 1 = p - 1 then (0 : M.carrier) else 0) = 0
          simp
        · change (if _ : (i : ℕ) = 0 then 0 else (0 : M.carrier)) = 0
          simp
      rw [e₁, e₂, add_zero, hlast, hlast, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.mulLeft_apply, ← pow_succ', Nat.sub_add_cancel hp.le, hr, tmul_zero, add_zero]
    · change ψ (coneDiag M M (0, Pi.single i m) + coneStep (𝟙 M) (0, Pi.single i m)) =
        M.d.rTensor _ (ψ (0, Pi.single i m)) +
          (LinearMap.mulLeft k r).lTensor _ (ψ (0, Pi.single i m))
      have e₁ : coneDiag M M (0, Pi.single i m) = (0, Pi.single i (M.d m)) :=
        Prod.ext M.d.map_zero (funext fun l => Pi.apply_single (fun _ => M.d)
          (fun _ => M.d.map_zero) i m l)
      rw [e₁, map_add, hsingle, hstep, hsingle, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.mulLeft_apply, ← pow_succ']
  · by_cases h : i < p - 1
    · refine ⟨(0, Pi.single ⟨i, h⟩ m), Submodule.mem_prod.2 ⟨zero_mem _, Submodule.mem_pi.2
        fun l _ => ?_⟩, hsingle ⟨i, h⟩ m⟩
      rcases eq_or_ne l ⟨i, h⟩ with rfl | hl
      · simpa using hm
      · simp [Pi.single_eq_of_ne hl]
    · obtain rfl : i = p - 1 := by omega
      refine ⟨(m, 0), Submodule.mem_prod.2 ⟨?_, zero_mem _⟩, hlast m⟩
      rw [Nat.cast_sub hp.le]
      simpa using hm

/-- The map of cones which is `u` on the component `∂ ^ (p - 1) ⊗ M` and the identity on the
others. -/
def coneOfId (u : M ⟶ N) : cone (𝟙 M) ⟶ cone u where
  toLinearMap := u.toLinearMap.prodMap LinearMap.id
  map_mem _ _ hx := Submodule.mem_prod.2
    ⟨u.map_mem _ _ (Submodule.mem_prod.1 hx).1, (Submodule.mem_prod.1 hx).2⟩
  map_d x := by
    refine Prod.ext ?_ rfl
    change u.toLinearMap (M.d x.1 + ∑ i : Fin (p - 1), if i.val + 1 = p - 1 then x.2 i else 0) =
      N.d (u.toLinearMap x.1) +
        ∑ i : Fin (p - 1), if i.val + 1 = p - 1 then u.toLinearMap (x.2 i) else 0
    rw [map_add, u.map_d, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

/-- A map from a cone by its values on the two parts. -/
theorem cone_hom_apply {u : M ⟶ N} {P : Mod A} (φ : cone u ⟶ P) (x : (cone u).carrier) :
    φ.toLinearMap x =
      (coneIncl u ≫ φ).toLinearMap x.1 + (coneOfId u ≫ φ).toLinearMap (0, x.2) :=
  (congrArg φ.toLinearMap (Prod.ext
    (((congrArg (x.1 + ·) (map_zero u.toLinearMap)).trans (add_zero x.1)).symm :)
    (zero_add x.2).symm)).trans
      (φ.toLinearMap.map_add ((coneIncl u).toLinearMap x.1) ((coneOfId u).toLinearMap (0, x.2)))

/-- Two maps from a cone agree if they do on its two parts. -/
theorem cone_hom_ext {u : M ⟶ N} {P : Mod A} {φ ψ : cone u ⟶ P}
    (h₁ : coneIncl u ≫ φ = coneIncl u ≫ ψ) (h₂ : coneOfId u ≫ φ = coneOfId u ≫ ψ) : φ = ψ :=
  hom_ext fun x => by rw [cone_hom_apply, h₁, h₂, ← cone_hom_apply]

/-- The map from the cone of `u` given by maps from `N` and from `H ⊗ M` that agree on `M`. -/
def pushoutDesc {u : M ⟶ N} {P : Mod A} (f : N ⟶ P) (g : cone (𝟙 M) ⟶ P)
    (h : u ≫ f = coneIncl (𝟙 M) ≫ g) : cone u ⟶ P where
  toLinearMap := f.toLinearMap.coprod (g.toLinearMap.comp (LinearMap.inr _ _ _))
  map_mem _ _ hx := add_mem (f.map_mem _ _ (Submodule.mem_prod.1 hx).1)
    (g.map_mem _ _ (Submodule.mem_prod.2 ⟨zero_mem _, (Submodule.mem_prod.1 hx).2⟩))
  map_d x := by
    have hm (m : M.carrier) : f.toLinearMap (u.toLinearMap m) = g.toLinearMap (m, 0) :=
      congrArg (fun φ : M ⟶ P => φ.toLinearMap m) h
    set s := ∑ i : Fin (p - 1), if i.val + 1 = p - 1 then x.2 i else 0 with hs
    have hu : ((cone u).d x).1 = N.d x.1 + u.toLinearMap s := by
      change N.d x.1 +
        (∑ i : Fin (p - 1), if i.val + 1 = p - 1 then u.toLinearMap (x.2 i) else 0) = _
      rw [hs, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    have hg : (cone (𝟙 M)).d (0, x.2) = (s, 0) + (0, ((cone u).d x).2) := by
      refine Prod.ext ?_ ?_
      · change M.d 0 + s = s + 0
        rw [map_zero, zero_add, add_zero]
      · exact (zero_add _).symm
    have h₁ : f.toLinearMap ((cone u).d x).1 = P.d (f.toLinearMap x.1) + g.toLinearMap (s, 0) :=
      (congrArg f.toLinearMap hu).trans (by rw [map_add, f.map_d, hm])
    have h₂ : g.toLinearMap (s, 0) + g.toLinearMap (0, ((cone u).d x).2) =
        P.d (g.toLinearMap (0, x.2)) :=
      (g.toLinearMap.map_add _ _).symm.trans ((congrArg g.toLinearMap hg.symm).trans (g.map_d _))
    exact (congrArg (· + g.toLinearMap (0, ((cone u).d x).2)) h₁).trans ((add_assoc _ _ _).trans
      ((congrArg (P.d (f.toLinearMap x.1) + ·) h₂).trans (P.d.map_add _ _).symm))

/-- **The cone is a push-out** of `u : M → N` and of the embedding `M → H ⊗ M`. -/
theorem isPushout_cone (u : M ⟶ N) :
    IsPushout u (coneIncl (𝟙 M)) (coneIncl u) (coneOfId u) := by
  have h₁ {P : Mod A} (f : N ⟶ P) (g : cone (𝟙 M) ⟶ P) (h : u ≫ f = coneIncl (𝟙 M) ≫ g) :
      coneIncl u ≫ pushoutDesc f g h = f := hom_ext fun m =>
    (congrArg (f.toLinearMap m + ·) (g.toLinearMap.map_zero)).trans (add_zero _)
  have h₂ {P : Mod A} (f : N ⟶ P) (g : cone (𝟙 M) ⟶ P) (h : u ≫ f = coneIncl (𝟙 M) ≫ g) :
      coneOfId u ≫ pushoutDesc f g h = g := hom_ext fun x => by
    have e := congrArg (fun φ : M ⟶ P => φ.toLinearMap x.1) h
    refine (congrArg (· + g.toLinearMap (0, x.2)) e).trans
      ((g.toLinearMap.map_add (x.1, 0) (0, x.2)).symm.trans (congrArg g.toLinearMap ?_))
    exact Prod.ext (add_zero _) (zero_add _)
  exact ⟨⟨hom_ext fun _ => Prod.ext rfl rfl⟩, ⟨Limits.PushoutCocone.IsColimit.mk _
    (fun s => pushoutDesc s.inl s.inr s.condition) (fun s => h₁ _ _ _) (fun s => h₂ _ _ _)
    fun s φ e₁ e₂ => cone_hom_ext (e₁.trans (h₁ _ _ _).symm) (e₂.trans (h₂ _ _ _).symm)⟩⟩

end Mod

/-- A sextuple `X → Y → Z → X[1]` of the homotopy category is an **exact triangle** when it is
isomorphic to a standard one: to `M → N → C → M[1]`, where `C` is a push-out of a morphism
`u : M → N` of p-DG modules and of the embedding `M → H ⊗ M`, and the last map is zero on `N` and
the projection on `H ⊗ M`.  Here `H ⊗ M` is the cone of the identity. -/
def HomotopyCategory.IsExactTriple {X Y Z : HomotopyCategory A} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Z ⟶ (HomotopyCategory.suspension A).obj X) : Prop :=
  ∃ (M N C : Mod A) (u : M ⟶ N) (v : N ⟶ C) (u' : Mod.cone (𝟙 M) ⟶ C) (w : C ⟶ Mod.suspension M)
    (a : X ≅ (toHomotopy A).obj M) (b : Y ≅ (toHomotopy A).obj N) (c : Z ≅ (toHomotopy A).obj C),
    IsPushout u (Mod.coneIncl (𝟙 M)) v u' ∧ v ≫ w = 0 ∧ u' ≫ w = Mod.coneProj (𝟙 M) ∧
      f ≫ b.hom = a.hom ≫ (toHomotopy A).map u ∧ g ≫ c.hom = b.hom ≫ (toHomotopy A).map v ∧
        h ≫ (HomotopyCategory.suspension A).map a.hom = c.hom ≫ (toHomotopy A).map w

/-- **Exact triangles of the derived category** are the sextuples isomorphic to the images of
exact triangles of the homotopy category. -/
theorem isExactTriple_iff {X Y Z : DerivedCategory A} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : Z ⟶ (DerivedCategory.suspension A).obj X} :
    IsExactTriple f g h ↔ ∃ (X' Y' Z' : HomotopyCategory A) (f' : X' ⟶ Y') (g' : Y' ⟶ Z')
      (h' : Z' ⟶ (HomotopyCategory.suspension A).obj X') (a : X ≅ (derivedQ A).obj X')
      (b : Y ≅ (derivedQ A).obj Y') (c : Z ≅ (derivedQ A).obj Z'),
      HomotopyCategory.IsExactTriple f' g' h' ∧ f ≫ b.hom = a.hom ≫ (derivedQ A).map f' ∧
        g ≫ c.hom = b.hom ≫ (derivedQ A).map g' ∧
          h ≫ (DerivedCategory.suspension A).map a.hom = c.hom ≫ (derivedQ A).map h' := by
  constructor
  · rintro ⟨M, N, u, a, b, c, hf, hg, hh⟩
    refine ⟨_, _, _, (toHomotopy A).map u, (toHomotopy A).map (Mod.coneIncl u),
      (toHomotopy A).map (Mod.coneProj u), a, b, c, ⟨M, N, _, u, _, _, Mod.coneProj u, Iso.refl _,
        Iso.refl _, Iso.refl _, Mod.isPushout_cone u, ?_, ?_, ?_, ?_, ?_⟩, hf, hg, ?_⟩
    · exact Mod.hom_ext fun _ => Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl
    · exact Mod.hom_ext fun _ => Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl
    · simp
    · simp
    · exact (congrArg ((toHomotopy A).map (Mod.coneProj u) ≫ ·)
        ((HomotopyCategory.suspension A).map_id _)).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)
    · exact (congrArg (h ≫ ·) (Category.comp_id _).symm).trans hh
  · rintro ⟨X', Y', Z', f', g', h', a, b, c, ⟨M, N, C, u, v, u', w, a', b', c', hC, hv, hu', h₁, h₂,
      h₃⟩, e₁, e₂, e₃⟩
    let φ : C ≅ Mod.cone u := hC.isoIsPushout _ _ (Mod.isPushout_cone u)
    have hφv : v ≫ φ.hom = Mod.coneIncl u := hC.inl_isoIsPushout_hom _ _ _
    have hφ : φ.hom ≫ Mod.coneProj u = w := by
      refine hC.hom_ext ?_ ?_
      · rw [reassoc_of% hφv, hv]
        exact Mod.hom_ext fun _ => Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl
      · rw [reassoc_of% (hC.inr_isoIsPushout_hom _ _ (Mod.isPushout_cone u)), hu']
        exact Mod.hom_ext fun _ => Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl
    refine ⟨M, N, u, a ≪≫ (derivedQ A).mapIso a', b ≪≫ (derivedQ A).mapIso b',
      c ≪≫ (derivedQ A).mapIso (c' ≪≫ (toHomotopy A).mapIso φ), ?_, ?_, ?_⟩
    · change f ≫ b.hom ≫ (derivedQ A).map b'.hom =
        (a.hom ≫ (derivedQ A).map a'.hom) ≫ (derivedQ A).map ((toHomotopy A).map u)
      rw [reassoc_of% e₁, ← Functor.map_comp, h₁, Functor.map_comp, Category.assoc]
    · change g ≫ c.hom ≫ (derivedQ A).map (c'.hom ≫ (toHomotopy A).map φ.hom) =
        (b.hom ≫ (derivedQ A).map b'.hom) ≫ (derivedQ A).map ((toHomotopy A).map (Mod.coneIncl u))
      rw [reassoc_of% e₂, ← Functor.map_comp, reassoc_of% h₂, ← Functor.map_comp, hφv,
        Functor.map_comp, Category.assoc]
    · have e₄ : h ≫ (DerivedCategory.suspension A).map (a.hom ≫ (derivedQ A).map a'.hom) =
          c.hom ≫ (derivedQ A).map (h' ≫ (HomotopyCategory.suspension A).map a'.hom) := by
        rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ (derivedQ A).map ((HomotopyCategory.suspension A).map a'.hom)) e₃
      refine (congrArg (h ≫ ·) (Category.comp_id _)).trans (e₄.trans ?_)
      change _ = (c.hom ≫ (derivedQ A).map (c'.hom ≫ (toHomotopy A).map φ.hom)) ≫
        (derivedQ A).map ((toHomotopy A).map (Mod.coneProj u))
      rw [h₃, Category.assoc, ← Functor.map_comp, Category.assoc, ← Functor.map_comp, hφ]
      rfl

end PDG
