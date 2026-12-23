import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Geometry.FreeExtension
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.MainEquivalence.Punctured.FreeVariables
import Canon.Lemmas.MainEquivalence.Push.PairAtlas
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# The numbers of a free atlas

Let a free atlas be an affine space over a family `S`.  If the points over one point of `S` have a
universal one, and this is an affine space, then its dimension is the difference of that of the
atlas over `S` and that of the coproduct of the atlas with itself over the atlas.

## Main results

* `BunUnipotent.IsFreeExtension.card_eq`: polynomial algebras over a field.
* `MainEquivalence.exists_coproduct_of_hom`: changes of one summand of a coproduct.
* `MainEquivalence.IsFreeAtlas.card_eq_add`: **the dimension of the universal point.**
-/

noncomputable section

universe u

open CategoryTheory Limits
open DerivedGeometry (ClassicalPrestack)

namespace BunUnipotent

/-- The number of variables of a polynomial algebra over a field. -/
theorem IsFreeExtension.card_eq {k : Type u} [Field k] {A : CommAlgCat.{u} k} {n m : ℕ}
    {f g : CommAlgCat.of k k ⟶ A} {x : Fin n → A} {y : Fin m → A} (hx : IsFreeExtension f x)
    (hy : IsFreeExtension g y) : n = m := by
  obtain ⟨a, -⟩ := hx.exists_iso_mvPolynomial
  obtain ⟨b, -⟩ := hy.exists_iso_mvPolynomial
  have h := ringKrullDim_eq_of_ringEquiv
    (CommAlgCat.algEquivOfIso (a ≪≫ b.symm)).toRingEquiv
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field] at h
  simpa using h

end BunUnipotent

namespace MainEquivalence

open BunUnipotent

variable {k : Type u} [CommRing k] {P : ClassicalPrestack k}

/-- **Changes of one summand of a coproduct** keep the number of variables. -/
theorem exists_coproduct_of_hom {a a' b c : P.obj} (g : a ⟶ a') {i : a ⟶ c} {j : b ⟶ c} {n : ℕ}
    {x : Fin n → P.p.obj c} (hx : IsFreeExtension (P.p.map i) x)
    (h : ∀ {d : P.obj} (f : a ⟶ d) (g : b ⟶ d), ∃! h : c ⟶ d, i ≫ h = f ∧ j ≫ h = g) :
    ∃ (c' : P.obj) (i' : a' ⟶ c') (j' : b ⟶ c') (x' : Fin n → P.p.obj c'),
      IsFreeExtension (P.p.map i') x' ∧
        ∀ {d : P.obj} (f : a' ⟶ d) (g : b ⟶ d), ∃! h : c' ⟶ d, i' ≫ h = f ∧ j' ≫ h = g := by
  let A := CommAlgCat.of k (MvPolynomial (Fin n) (P.p.obj a'))
  let e : P.p.obj a' ⟶ A := CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ _)
  have hA : IsFreeExtension e MvPolynomial.X := isFreeExtension_mvPolynomial _ n
  obtain ⟨u, ⟨hu, hux⟩, -⟩ := hx A (P.p.map g ≫ e) MvPolynomial.X
  obtain ⟨c', m, hm⟩ := P.exists_lift c u
  let ε : A ≅ P.p.obj c' := (eqToIso (IsHomLift.codomain_eq P.p u m)).symm
  have hm' : P.p.map m = u ≫ ε.hom := (IsHomLift.fac' P.p u m).trans (by simp [ε])
  obtain ⟨i', ⟨hi, hi'⟩, -⟩ := P.existsUnique_factor g (i ≫ m) (e ≫ ε.hom) (by
    rw [P.p.map_comp, hm', reassoc_of% hu])
  have hx' : IsFreeExtension (P.p.map i') fun t => ε.hom (MvPolynomial.X t) :=
    hA.of_iso (.refl _) ε (by rw [hi]; exact Category.id_comp _)
  refine ⟨c', i', j ≫ m, _, hx', fun {d} f v => ?_⟩
  obtain ⟨w, ⟨hw, hw'⟩, hwu⟩ := h (g ≫ f) v
  obtain ⟨q, ⟨hq, hqx⟩, hqu⟩ := hx' _ (P.p.map f) fun t => P.p.map w (x t)
  have key (q : P.p.obj c' ⟶ P.p.obj d) (hq : P.p.map i' ≫ q = P.p.map f) :
      P.p.map m ≫ q = P.p.map w ↔ ∀ t, q (ε.hom (MvPolynomial.X t)) = P.p.map w (x t) := by
    refine ⟨fun e t => ?_, fun e => (hx _ (P.p.map (g ≫ f)) fun t => P.p.map w (x t)).unique
      ⟨?_, fun t => ?_⟩ ⟨by rw [← P.p.map_comp, hw], fun _ => rfl⟩⟩
    · rw [← e, hm', ← hux]
      rfl
    · rw [← P.p.map_comp_assoc, ← hi', P.p.map_comp_assoc, hq, P.p.map_comp]
    · rw [hm', ← e t, ← hux]
      rfl
  obtain ⟨χ, ⟨hχ, hχ'⟩, hχu⟩ := P.existsUnique_factor m w q ((key q hq).2 hqx)
  refine ⟨χ, ⟨(P.existsUnique_factor g (g ≫ f) (P.p.map f) (P.p.map_comp _ _).symm).unique
    ⟨by rw [P.p.map_comp, hχ, hq], by rw [reassoc_of% hi', hχ', hw]⟩ ⟨rfl, rfl⟩,
    by rw [Category.assoc, hχ', hw']⟩, fun χ' ⟨h₁, h₂⟩ => ?_⟩
  have h₃ : m ≫ χ' = w := hwu _ ⟨by rw [← reassoc_of% hi', h₁], by rw [← Category.assoc, h₂]⟩
  have h₄ : P.p.map i' ≫ P.p.map χ' = P.p.map f := by rw [← P.p.map_comp, h₁]
  exact hχu _ ⟨hqu _ ⟨h₄, (key _ h₄).1 (by rw [← P.p.map_comp, h₃])⟩, h₃⟩

/-- **The dimension of the universal point.** Let a free atlas be an affine space over a family `S`.
If the points over one point of `S` have a universal one, and this is an affine space, then its
dimension is the difference of that of the atlas over `S` and that of the coproduct of the atlas
with itself over the atlas. -/
theorem IsFreeAtlas.card_eq_add {k : Type u} [Field k] {P : ClassicalPrestack k} {z : P.obj}
    (hz : IsFreeAtlas P.p z) {S : CommAlgCat.{u} k} {β : ∀ a : P.obj, S ⟶ P.p.obj a}
    (hβ : ∀ {a b : P.obj} (m : a ⟶ b), β a ≫ P.p.map m = β b) {n : ℕ} {x : Fin n → P.p.obj z}
    (hx : IsFreeExtension (β z) x) {d : BinaryCofan z z} (hd : IsColimit d) {r : ℕ}
    {y : Fin r → P.p.obj d.pt} (hy : IsFreeExtension (P.p.map d.inl) y) (q : S ⟶ .of k k)
    {e : P.obj} {γ : CommAlgCat.of k k ⟶ P.p.obj e} (he : β e = q ≫ γ) {N : ℕ}
    {v : Fin N → P.p.obj e} (hv : IsFreeExtension γ v)
    (hu : ∀ a : P.obj, Algebra.FiniteType k (P.p.obj a) → IsReduced (P.p.obj a) →
      (∃ φ, β a = q ≫ φ) → Nonempty (Unique (e ⟶ a))) : n = N + r := by
  have hk {A : CommAlgCat.{u} k} (f g : CommAlgCat.of k k ⟶ A) : f = g :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  have hft {a : P.obj} {γ' : CommAlgCat.of k k ⟶ P.p.obj a} {l : ℕ} {w : Fin l → P.p.obj a}
      (h : IsFreeExtension γ' w) (h' : ∃ φ, β a = q ≫ φ) : Nonempty (Unique (e ⟶ a)) := by
    obtain ⟨σ, -⟩ := h.exists_iso_mvPolynomial
    exact hu a (.equiv (inferInstanceAs (Algebra.FiniteType k (MvPolynomial (Fin l) k)))
      (CommAlgCat.algEquivOfIso σ)) (isReduced_of_injective _
        (CommAlgCat.algEquivOfIso σ).symm.injective) h'
  obtain ⟨c, i, j, r', y', hy', hc⟩ := isFreeAtlas_iff.1 hz e
  have hvc := hv.trans hy'
  -- the atlas over the point
  let A := CommAlgCat.of k (MvPolynomial (Fin n) k)
  let ι : CommAlgCat.of k k ⟶ A := CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ _)
  have hA : IsFreeExtension ι MvPolynomial.X := isFreeExtension_mvPolynomial (.of k k) n
  obtain ⟨t, ⟨ht, htx⟩, -⟩ := hx A (q ≫ ι) MvPolynomial.X
  obtain ⟨w, m, hm⟩ := P.exists_lift z t
  let ε : A ≅ P.p.obj w := (eqToIso (IsHomLift.codomain_eq P.p t m)).symm
  have hm' : P.p.map m = t ≫ ε.hom := (IsHomLift.fac' P.p t m).trans (by simp [ε])
  have hw : IsFreeExtension (ι ≫ ε.hom) fun s => ε.hom (MvPolynomial.X s) :=
    hA.of_iso (.refl _) ε (Category.id_comp _)
  have hβw : β w = q ≫ ι ≫ ε.hom := by rw [← hβ m, hm', reassoc_of% ht]
  have hβc : β c = q ≫ γ ≫ P.p.map i := by rw [← hβ i, he, Category.assoc]
  obtain ⟨ue⟩ := hft hw ⟨_, hβw⟩
  obtain ⟨uc⟩ := hft hvc ⟨_, hβc⟩
  obtain ⟨h, ⟨hi, hj⟩, -⟩ := hc ue.default m
  obtain ⟨g₀, ⟨-, hgx⟩, -⟩ := hw (P.p.obj c) (γ ≫ P.p.map i) fun s => P.p.map j (x s)
  obtain ⟨g, ⟨hg₀, hg⟩, -⟩ := P.existsUnique_factor m j g₀ <| by
    refine (hx _ (β c) fun s => P.p.map j (x s)).unique ⟨?_, fun s => ?_⟩ ⟨hβ j, fun _ => rfl⟩
    · rw [reassoc_of% hβ m, hβw, hβc, Category.assoc]
      exact congrArg (q ≫ ·) (hk _ _)
    · rw [← hgx s, hm']
      exact congrArg (fun a => g₀ (ε.hom a)) (htx s)
  have hhg : h ≫ g = 𝟙 c := (hc i j).unique ⟨(uc.uniq _).trans (uc.uniq _).symm,
    by rw [reassoc_of% hj, hg]⟩ ⟨Category.comp_id _, Category.comp_id _⟩
  have hgh : g ≫ h = 𝟙 w := by
    refine (P.existsUnique_factor m m (𝟙 _) (Category.comp_id _)).unique
      ⟨(hw _ (ι ≫ ε.hom) fun s => ε.hom (MvPolynomial.X s)).unique ⟨hk _ _, fun s => ?_⟩
        ⟨Category.comp_id _, fun _ => rfl⟩, by rw [reassoc_of% hg, hj]⟩
      ⟨P.p.map_id _, Category.comp_id _⟩
    refine Eq.trans ?_ (congrArg ε.hom (htx s))
    refine (congrArg (fun f => f.hom (ε.hom (MvPolynomial.X s))) (P.p.map_comp g h)).trans ?_
    rw [hg₀]
    refine (congrArg (P.p.map h) (hgx s)).trans ?_
    exact congrArg (fun f => f.hom (x s)) ((P.p.map_comp j h).symm.trans
      ((congrArg P.p.map hj).trans hm'))
  have h₁ : n = N + r' :=
    hw.card_eq (hvc.of_iso (.refl _) (P.p.mapIso ⟨h, g, hhg, hgh⟩) (Category.id_comp _))
  have h₂ : r' = r := by
    obtain ⟨c₁, i₁, j₁, x₁, hx₁, hc₁⟩ := exists_coproduct_of_hom i hy' hc
    obtain ⟨c₂, i₂, j₂, x₂, hx₂, hc₂⟩ := exists_coproduct_of_hom j hy fun f g => by
      obtain ⟨h, h₁, h₂⟩ := BinaryCofan.IsColimit.desc' hd f g
      exact ⟨h, ⟨h₁, h₂⟩, fun h' hh => BinaryCofan.IsColimit.hom_ext hd (hh.1.trans h₁.symm)
        (hh.2.trans h₂.symm)⟩
    obtain ⟨f, ⟨hf, hf'⟩, -⟩ := hc₁ i₂ j₂
    obtain ⟨g, ⟨hg, hg'⟩, -⟩ := hc₂ i₁ j₁
    let τ : c₁ ≅ c₂ := ⟨f, g,
      (hc₁ i₁ j₁).unique ⟨by rw [reassoc_of% hf, hg], by rw [reassoc_of% hf', hg']⟩
        ⟨Category.comp_id _, Category.comp_id _⟩,
      (hc₂ i₂ j₂).unique ⟨by rw [reassoc_of% hg, hf], by rw [reassoc_of% hg', hf']⟩
        ⟨Category.comp_id _, Category.comp_id _⟩⟩
    have := ((hvc.trans hx₁).of_iso (.refl _) (P.p.mapIso τ) (Category.id_comp _)).card_eq
      (hvc.trans hx₂)
    omega
  rw [h₁, h₂]

end MainEquivalence

end
