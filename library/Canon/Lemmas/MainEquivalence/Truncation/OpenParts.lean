import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Glue
import Canon.MainEquivalence.ContractingChart

/-!
# Open parts of a prestack and its points over the ground field

Over a field, an open part of a quasi-compact part is quasi-compact. Over an algebraically closed
field, an open part of a chart of finite type is known from its points over this field.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_comp_eq_iff`
* `DerivedGeometry.ClassicalPrestack.IsOpenPart.isQuasiCompactPart`
* `DerivedGeometry.ClassicalPrestack.map_eq_top_of_forall_point`
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

section Away

variable {a a' : X.obj} {m : a ⟶ a'} (g : X.p.obj a) {B : Type u} [CommRing B] [Algebra k B]
  [Algebra (X.p.obj a) B] [IsScalarTower k (X.p.obj a) B] [IsLocalization.Away g B]
  (e : CommAlgCat.of k B ≅ X.p.obj a')
  (hm : X.p.map m = CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a) B) ≫ e.hom)

include g hm

/-- Maps of points factor through a principal open part where its function is invertible. -/
theorem exists_comp_eq_iff {x : X.obj} (f : a ⟶ x) :
    (∃ f' : a' ⟶ x, m ≫ f' = f) ↔ IsUnit ((X.p.map f).hom g) := by
  constructor
  · rintro ⟨f', rfl⟩
    rw [Functor.map_comp, hm]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := B) g).map e.hom.hom.toRingHom).map
      (X.p.map f').hom.toRingHom
  · intro h
    let l : CommAlgCat.of k B ⟶ X.p.obj x :=
      CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := Submonoid.powers g) (f := (X.p.map f).hom)
        (fun ⟨_, n, hn⟩ => by subst hn; rw [map_pow]; exact h.pow n))
    obtain ⟨χ, -, hχ⟩ := X.exists_factor m f (e.inv ≫ l) (by
      rw [hm, Category.assoc, Iso.hom_inv_id_assoc]
      ext r
      exact (IsLocalization.lift_eq _ r).symm)
    exact ⟨χ, hχ⟩

/-- Principal open parts are epimorphisms of points. -/
theorem epi_of_isLocalization : Epi m where
  left_cancellation {x} χ χ' h := by
    refine X.hom_ext_of_factor m ((cancel_epi e.hom).1
      (CommAlgCat.hom_ext (AlgHom.ext fun r => ?_))) h
    refine DFunLike.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers g)
      (j := (e.hom ≫ X.p.map χ).hom.toRingHom) (k := (e.hom ≫ X.p.map χ').hom.toRingHom)
      (RingHom.ext fun r => ?_)) r
    have h₁ := congrArg X.p.map h
    rw [X.p.map_comp, X.p.map_comp, hm, Category.assoc, Category.assoc] at h₁
    exact congrArg (fun f => f.hom r) h₁

/-- Principal open parts of smooth charts are smooth charts. -/
theorem HasInfinitesimalLifting.of_isLocalization (ha : X.HasInfinitesimalLifting a) :
    X.HasInfinitesimalLifting a' :=
  let i := IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g) B
  ha.away m g (CommAlgCat.isoMk (i.restrictScalars k) ≪≫ e) (by
    rw [hm, Iso.trans_hom, ← Category.assoc]
    congr 1
    ext r
    exact (i.commutes r).symm)

end Away

/-- The image of an ideal along a composition of maps of points. -/
theorem map_comp_eq {a b c : X.obj} (f : a ⟶ b) (g : b ⟶ c) (I : Ideal (X.p.obj a)) :
    I.map (X.p.map (f ≫ g)).hom = (I.map (X.p.map f).hom).map (X.p.map g).hom := by
  rw [Functor.map_comp]
  exact (Ideal.map_map (X.p.map f).hom.toRingHom (X.p.map g).hom.toRingHom).symm

theorem isUnit_of_bijective {x : X.obj} (hx : Function.Bijective (algebraMap k (X.p.obj x)))
    {a : X.p.obj x} (ha : a ≠ 0) : IsUnit a := by
  obtain ⟨c, rfl⟩ := hx.2 a
  exact (IsUnit.mk0 c fun h => ha (by rw [h, map_zero])).map _

/-- An ideal has no zero at a point over the ground field if one of its elements has none. -/
theorem map_eq_top_iff {a x : X.obj} (hx : Function.Bijective (algebraMap k (X.p.obj x)))
    (f : a ⟶ x) (I : Ideal (X.p.obj a)) :
    I.map (X.p.map f).hom = ⊤ ↔ ∃ r ∈ I, (X.p.map f).hom r ≠ 0 := by
  refine ⟨fun h => ?_, fun ⟨r, hr, h⟩ =>
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hr) (isUnit_of_bijective hx h)⟩
  by_contra! h₀
  have h₁ : I.map (X.p.map f).hom = ⊥ := (Ideal.map_eq_bot_iff_le_ker _).2 h₀
  have : Nontrivial (X.p.obj x) := hx.1.nontrivial
  exact bot_ne_top (h₁.symm.trans h)

/-- A point over the ground field of the algebra of a point of a prestack gives one of the
prestack. -/
theorem exists_point (a : X.obj) (p : X.p.obj a →ₐ[k] k) :
    ∃ (x : X.obj) (f : a ⟶ x), Function.Bijective (algebraMap k (X.p.obj x)) ∧
      ∀ r, (X.p.map f).hom r = algebraMap k (X.p.obj x) (p r) := by
  obtain ⟨x, f, e, hf⟩ := X.exists_lift_iso a (CommAlgCat.ofHom p : X.p.obj a ⟶ CommAlgCat.of k k)
  have he (c : k) : e.hom.hom c = algebraMap k (X.p.obj x) c := e.hom.hom.commutes c
  refine ⟨x, f, ?_, fun r => ?_⟩
  · rw [← funext he]
    exact (CommAlgCat.algEquivOfIso e).bijective
  · rw [hf, ← he]
    rfl

/-- **Open parts of quasi-compact parts** are quasi-compact. -/
theorem IsOpenPart.isQuasiCompactPart {U V : ObjectProperty X.obj} (hU : X.IsOpenPart U)
    (hV : X.IsQuasiCompactPart V)
    (h : ∀ x : X.obj, Function.Bijective (algebraMap k (X.p.obj x)) → U x → V x) :
    X.IsQuasiCompactPart U := by
  obtain ⟨m, a, ha, hx⟩ := hV
  have (i : Fin m) : ∃ s : Finset (X.p.obj (a i)), ∀ (y : X.obj) (f : a i ⟶ y),
      U y ↔ (Ideal.span (s : Set (X.p.obj (a i)))).map (X.p.map f).hom = ⊤ := by
    have := (ha i).1
    have : IsNoetherianRing (X.p.obj (a i)) := Algebra.FiniteType.isNoetherianRing k _
    obtain ⟨I, hI⟩ := hU.exists_ideal (a i)
    obtain ⟨s, rfl⟩ := IsNoetherian.noetherian I
    exact ⟨s, hI⟩
  choose s hs using this
  have (j : Σ i, s i) : ∃ (b : X.obj) (g : a j.1 ⟶ b), Algebra.Smooth k (X.p.obj b) ∧
      X.HasInfinitesimalLifting b ∧ U b ∧ ∀ {x : X.obj} (f : a j.1 ⟶ x),
        (∃ f', g ≫ f' = f) ↔ IsUnit ((X.p.map f).hom (j.2 : X.p.obj (a j.1))) := by
    obtain ⟨i, r, hr⟩ := j
    let B := Localization.Away r
    obtain ⟨b, g, e, hg⟩ := X.exists_lift_iso (a i)
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj (a i)) B) :
        X.p.obj (a i) ⟶ CommAlgCat.of k B)
    have := (ha i).1
    have : Algebra.Smooth k B :=
      have := Algebra.Smooth.of_isLocalization_Away (R := X.p.obj (a i)) (A := B) r
      Algebra.Smooth.comp k (X.p.obj (a i)) B
    have hu {x : X.obj} (f : a i ⟶ x) := exists_comp_eq_iff r e hg f
    refine ⟨b, g, .of_equiv (CommAlgCat.algEquivOfIso e), (ha i).2.1.of_isLocalization r e hg,
      (hs i b g).2 ?_, hu⟩
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span hr))
      ((hu g).1 ⟨𝟙 _, Category.comp_id _⟩)
  choose b g hb using this
  let e := Fintype.equivFin (Σ i, s i)
  refine ⟨_, fun j => b (e.symm j), fun j => ⟨(hb _).1, (hb _).2.1, (hb _).2.2.1⟩,
    fun x hx' hUx => ?_⟩
  obtain ⟨i, ⟨f⟩⟩ := hx x hx' (h x hx' hUx)
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ s i, (X.p.map f).hom r ≠ 0 := by
    by_contra! h₀
    obtain ⟨r, hr, hr'⟩ := (map_eq_top_iff hx' f _).1 ((hs i x f).1 hUx)
    exact hr' (Ideal.span_le (I := RingHom.ker (X.p.map f).hom).2 h₀ hr)
  obtain ⟨f', -⟩ := ((hb ⟨i, r, hr⟩).2.2.2 f).2 (isUnit_of_bijective hx' hr')
  exact ⟨e ⟨i, r, hr⟩, ⟨eqToHom (congrArg b (e.symm_apply_apply _)) ≫ f'⟩⟩

/-- If all zeros over the ground field of an ideal are zeros of another one, all its zeros are. -/
theorem map_eq_top_of_forall_point [IsAlgClosed k] {a : X.obj} [Algebra.FiniteType k (X.p.obj a)]
    {I J : Ideal (X.p.obj a)} (h : ∀ (x : X.obj) (f : a ⟶ x),
      Function.Bijective (algebraMap k (X.p.obj x)) → J.map (X.p.map f).hom = ⊤ →
        I.map (X.p.map f).hom = ⊤) {y : X.obj} (f : a ⟶ y) (hJ : J.map (X.p.map f).hom = ⊤) :
    I.map (X.p.map f).hom = ⊤ := by
  have hle : J ≤ I.radical := fun r hr =>
    FurtherNotions.WeightFiltration.exists_pow_mem_of_forall_point fun q hq => by
      obtain ⟨x, g, hx, hg⟩ := exists_point a q
      by_contra hr'
      obtain ⟨t, ht, ht'⟩ := (map_eq_top_iff hx g I).1 (h x g hx ((map_eq_top_iff hx g J).2
        ⟨r, hr, by rwa [hg, Ne, map_eq_zero_iff _ hx.1]⟩))
      exact ht' (by rw [hg, hq t ht, map_zero])
  exact Ideal.radical_eq_top.1 (eq_top_iff.2 (hJ.symm.le.trans
    ((Ideal.map_mono hle).trans (Ideal.map_radical_le _))))

end DerivedGeometry.ClassicalPrestack

end
