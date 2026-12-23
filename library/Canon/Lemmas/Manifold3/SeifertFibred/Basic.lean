import Canon.Lemmas.Manifold3.SeifertFibred.Model
import Canon.Lemmas.Manifold3.SeifertFibred.Regime

/-!
# Seifert fibrations: general lemmas

* `Manifold3.SeifertFibration.ofLocalModels`: a Seifert fibration of an orientable 3-manifold
  from a partition with fibred solid torus neighbourhoods (the fibres are then circles).
* `Manifold3.SeifertFibration.map`: transport along a homeomorphism.
* `Manifold3.SeifertFibration.restrict`: restriction to an open union of fibres.
* `Manifold3.SeifertFibration.nonempty_compl_fibre`: the complement of a fibre is Seifert fibred.
* The fibres are compact, connected and closed; every point has a neighbourhood homeomorphic
  to the solid torus.
-/

open scoped Topology

namespace Manifold3

/-- A set is a union of classes of an equivalence relation exactly when it is closed under the
relation. -/
theorem saturated_iff {M : Type*} {r : Setoid M} {N : Set M} :
    (∀ d ∈ r.classes, (d ∩ N).Nonempty → d ⊆ N) ↔ ∀ a ∈ N, ∀ b, r.r a b → b ∈ N := by
  constructor
  · intro h a ha b hab
    exact h _ (r.mem_classes a) ⟨a, r.refl a, ha⟩ (r.symm hab)
  · rintro h d ⟨x, rfl⟩ ⟨a, hax, ha⟩ b hbx
    exact h a ha b (r.trans hax (r.symm hbx))

variable {M : Type*} [TopologicalSpace M]

/-- The local model of a Seifert fibration in terms of the relation "lying on one fibre": every
point has a neighbourhood of its fibre that is a union of fibres and a fibred solid torus. -/
theorem SeifertFibration.exists_nhds (S : SeifertFibration M) (x : M) :
    ∃ (N : Set M) (p q : ℤ) (e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | S.fibres.r y x} ∧ (∀ a ∈ N, ∀ b, S.fibres.r a b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, S.fibres.r a b ↔ (fibredSolidTorus p q).r (e a) (e b) := by
  obtain ⟨N, p, q, e, hN, hsat, hpq, hq, hcomap⟩ :=
    S.exists_fibredSolidTorus _ (S.fibres.mem_classes x)
  refine ⟨N, p, q, e, hN, saturated_iff.mp hsat, hpq, hq, fun a b => ?_⟩
  have h : Setoid.comap Subtype.val S.fibres a b ↔ Setoid.comap e (fibredSolidTorus p q) a b := by
    rw [hcomap]
  simpa only [Setoid.comap_rel] using h

/-- A fibre of a partition with fibred solid torus neighbourhoods is a circle. -/
theorem nonempty_homeomorph_circle_of_nhds {r : Setoid M} {x : M} {N : Set M} {p q : ℤ}
    {e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle} (hN : N ∈ 𝓝ˢ {y | r.r y x})
    (hpq : IsCoprime p q) (hq : q ≠ 0)
    (he : ∀ a b : N, r.r a b ↔ (fibredSolidTorus p q).r (e a) (e b)) :
    Nonempty ({y | r.r y x} ≃ₜ Circle) := by
  have hcN : {y | r.r y x} ⊆ N := subset_of_mem_nhdsSet hN
  have hx : x ∈ N := hcN (r.refl x)
  obtain ⟨g⟩ := fibredSolidTorus_isCircle hpq hq _ ((fibredSolidTorus p q).mem_classes (e ⟨x, hx⟩))
  let h₁ : {y | r.r y x} ≃ₜ {v | (fibredSolidTorus p q).r v (e ⟨x, hx⟩)} :=
    { toFun := fun y => ⟨e ⟨y.1, hcN y.2⟩, (he ⟨y.1, hcN y.2⟩ ⟨x, hx⟩).mp y.2⟩
      invFun := fun v => ⟨(e.symm v.1).1,
        show r.r (e.symm v.1).1 x from (he (e.symm v.1) ⟨x, hx⟩).mpr (by
          rw [Homeomorph.apply_symm_apply]
          exact v.2)⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun v => Subtype.ext (by simp)
      continuous_toFun := Continuous.subtype_mk (e.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val _)) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp
        (e.symm.continuous.comp continuous_subtype_val)) _ }
  exact ⟨h₁.trans g⟩

/-- A partition of an orientable 3-manifold such that every point has a neighbourhood of its
class that is a union of classes and a fibred solid torus is the partition into fibres of a
Seifert fibration. -/
noncomputable def SeifertFibration.ofLocalModels (hM : IsOrientableManifold M) (r : Setoid M)
    (h : ∀ x : M, ∃ (N : Set M) (p q : ℤ) (e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | r.r y x} ∧ (∀ a ∈ N, ∀ b, r.r a b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, r.r a b ↔ (fibredSolidTorus p q).r (e a) (e b)) :
    SeifertFibration M where
  isOrientableManifold := hM
  fibres := r
  isCircle := by
    rintro c ⟨x, rfl⟩
    obtain ⟨N, p, q, e, hN, -, hpq, hq, he⟩ := h x
    exact nonempty_homeomorph_circle_of_nhds hN hpq hq he
  exists_fibredSolidTorus := by
    rintro c ⟨x, rfl⟩
    obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := h x
    refine ⟨N, p, q, e, hN, saturated_iff.mpr hsat, hpq, hq, ?_⟩
    ext a b
    simpa only [Setoid.comap_rel] using he a b

/-- Fibred solid torus neighbourhoods pull back along a homeomorphism: if the class of `h x` for
a partition of `M'` has a neighbourhood that is a union of classes and a fibred solid torus, then
so has the class of `x` for the pulled back partition of `M`. -/
theorem exists_nhds_comap {M' : Type*} [TopologicalSpace M'] (h : M ≃ₜ M') {r : Setoid M'} {x : M}
    (hloc : ∃ (N : Set M') (p q : ℤ) (e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | r.r y (h x)} ∧ (∀ a ∈ N, ∀ b, r.r a b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, r.r a b ↔ (fibredSolidTorus p q).r (e a) (e b)) :
    ∃ (N : Set M) (p q : ℤ) (e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | (Setoid.comap h r).r y x} ∧ (∀ a ∈ N, ∀ b, (Setoid.comap h r).r a b → b ∈ N) ∧
        IsCoprime p q ∧ q ≠ 0 ∧
        ∀ a b : N, (Setoid.comap h r).r a b ↔ (fibredSolidTorus p q).r (e a) (e b) := by
  obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := hloc
  let e₁ : (h ⁻¹' N : Set M) ≃ₜ N :=
    { toFun := fun y => ⟨h y.1, y.2⟩
      invFun := fun a => ⟨h.symm a.1, by
        change h (h.symm a.1) ∈ N
        rw [Homeomorph.apply_symm_apply]
        exact a.2⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun a => Subtype.ext (by simp)
      continuous_toFun := Continuous.subtype_mk (h.continuous.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (h.symm.continuous.comp continuous_subtype_val)
        fun a => by
          change h (h.symm a.1) ∈ N
          rw [Homeomorph.apply_symm_apply]
          exact a.2 }
  refine ⟨h ⁻¹' N, p, q, e₁.trans e, ?_, ?_, hpq, hq, ?_⟩
  · exact h.continuous.tendsto_nhdsSet (fun y hy => hy) hN
  · intro a ha b hab
    exact hsat _ ha _ hab
  · intro a b
    exact he (e₁ a) (e₁ b)

/-- A Seifert fibration is carried along a homeomorphism: the fibres of the image are the
images of the fibres. -/
noncomputable def SeifertFibration.map {M' : Type*} [TopologicalSpace M'] (S : SeifertFibration M)
    (h : M ≃ₜ M') : SeifertFibration M' :=
  SeifertFibration.ofLocalModels (S.isOrientableManifold.of_homeomorph h)
    (Setoid.comap h.symm S.fibres) fun x' => exists_nhds_comap h.symm (S.exists_nhds (h.symm x'))

/-- Admitting a Seifert fibration is invariant under homeomorphism. -/
theorem nonempty_seifertFibration_congr {M' : Type*} [TopologicalSpace M'] (h : M ≃ₜ M') :
    Nonempty (SeifertFibration M) ↔ Nonempty (SeifertFibration M') :=
  ⟨fun ⟨S⟩ => ⟨S.map h⟩, fun ⟨S⟩ => ⟨S.map h.symm⟩⟩

/-- Fibred solid torus neighbourhoods restrict to open unions of classes: if every class of a
partition of `M` has a neighbourhood that is a union of classes and a fibred solid torus, then so
has every class of the induced partition of an open subset `U` that is a union of classes. -/
theorem exists_nhds_restrict {r : Setoid M}
    (h : ∀ x : M, ∃ (N : Set M) (p q : ℤ) (e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | r.r y x} ∧ (∀ a ∈ N, ∀ b, r.r a b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, r.r a b ↔ (fibredSolidTorus p q).r (e a) (e b))
    (U : Set M) (hU : IsOpen U) (hUsat : ∀ a ∈ U, ∀ b, r.r a b → b ∈ U) (x : U) :
    ∃ (N : Set U) (p q : ℤ) (e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | (Setoid.comap (Subtype.val : U → M) r).r y x} ∧
        (∀ a ∈ N, ∀ b, (Setoid.comap (Subtype.val : U → M) r).r a b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, (Setoid.comap (Subtype.val : U → M) r).r a b ↔
          (fibredSolidTorus p q).r (e a) (e b) := by
  obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := h x.1
  have hcN : {y | r.r y x.1} ⊆ N := subset_of_mem_nhdsSet hN
  have hxN : x.1 ∈ N := hcN (r.refl x.1)
  -- the part of the model that lies in `U`
  let W : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := e '' {a : N | a.1 ∈ U}
  have hW : W ∈ 𝓝 (e ⟨x.1, hxN⟩) := by
    refine e.isOpenMap.image_mem_nhds ?_
    exact (hU.preimage continuous_subtype_val).mem_nhds x.2
  have hWsat : ∀ a ∈ W, ∀ b, (fibredSolidTorus p q).r a b → b ∈ W := by
    rintro _ ⟨a, ha, rfl⟩ b hab
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    refine hUsat a.1 ha _ ((he a (e.symm b)).mpr ?_)
    rw [Homeomorph.apply_symm_apply]
    exact hab
  obtain ⟨N₂, p', q', e₂, hN₂W, hN₂, hsat₂, hpq', hq', hcomap₂⟩ :=
    exists_fibredSolidTorus_subset hpq hq (e ⟨x.1, hxN⟩) hW hWsat
  have he₂ : ∀ a b : N₂,
      (fibredSolidTorus p q).r a b ↔ (fibredSolidTorus p' q').r (e₂ a) (e₂ b) := by
    intro a b
    have h : Setoid.comap Subtype.val (fibredSolidTorus p q) a b ↔
        Setoid.comap e₂ (fibredSolidTorus p' q') a b := by rw [hcomap₂]
    simpa only [Setoid.comap_rel] using h
  -- the neighbourhood in `U`
  let N' : Set U := {u | ∃ hu : u.1 ∈ N, e ⟨u.1, hu⟩ ∈ N₂}
  have hmemU : ∀ v : N₂, (e.symm v.1).1 ∈ U := by
    intro v
    obtain ⟨a, ha, hav⟩ := hN₂W v.2
    rw [← hav, Homeomorph.symm_apply_apply]
    exact ha
  let e' : N' ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle :=
    Homeomorph.trans
      { toFun := fun u => (⟨e ⟨u.1.1, u.2.1⟩, u.2.2⟩ : N₂)
        invFun := fun v => ⟨⟨(e.symm v.1).1, hmemU v⟩, (e.symm v.1).2, by simp⟩
        left_inv := fun u => Subtype.ext (Subtype.ext (by simp))
        right_inv := fun v => Subtype.ext (by simp)
        continuous_toFun := Continuous.subtype_mk (e.continuous.comp (Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val) _)) _
        continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
          (continuous_subtype_val.comp (e.symm.continuous.comp continuous_subtype_val)) _) _ }
      e₂
  refine ⟨N', p', q', e', ?_, ?_, hpq', hq', ?_⟩
  · rw [mem_nhdsSet_iff_forall]
    intro u hu
    have huN : u.1 ∈ N := hcN hu
    have h1 : N₂ ∈ 𝓝 (e ⟨u.1, huN⟩) := by
      refine mem_nhdsSet_iff_forall.mp hN₂ _ ?_
      exact (he ⟨u.1, huN⟩ ⟨x.1, hxN⟩).mp hu
    have h2 : e ⁻¹' N₂ ∈ 𝓝 (⟨u.1, huN⟩ : N) := e.continuous.continuousAt.preimage_mem_nhds h1
    obtain ⟨t, ht, hts⟩ := (mem_nhds_subtype N ⟨u.1, huN⟩ _).mp h2
    have h3 : N ∈ 𝓝 u.1 := mem_nhdsSet_iff_forall.mp hN _ hu
    have h4 : Subtype.val ⁻¹' (t ∩ N) ∈ 𝓝 u :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (Filter.inter_mem ht h3)
    refine Filter.mem_of_superset h4 ?_
    rintro v ⟨hvt, hvN⟩
    exact ⟨hvN, hts (show (⟨v.1, hvN⟩ : N).1 ∈ t from hvt)⟩
  · rintro a ⟨haN, ha⟩ b hab
    have hbN : b.1 ∈ N := hsat _ haN _ hab
    refine ⟨hbN, hsat₂ _ ha _ ?_⟩
    exact (he ⟨a.1, haN⟩ ⟨b.1, hbN⟩).mp hab
  · intro a b
    change r.r a.1.1 b.1.1 ↔ _
    rw [he ⟨a.1.1, a.2.1⟩ ⟨b.1.1, b.2.1⟩]
    exact he₂ ⟨e ⟨a.1.1, a.2.1⟩, a.2.2⟩ ⟨e ⟨b.1.1, b.2.1⟩, b.2.2⟩

/-- A Seifert fibration restricts to every open subset that is a union of fibres: the fibres of
the restriction are the fibres lying in the subset. -/
noncomputable def SeifertFibration.restrict (S : SeifertFibration M) (U : Set M) (hU : IsOpen U)
    (hUsat : ∀ a ∈ U, ∀ b, S.fibres.r a b → b ∈ U) : SeifertFibration U :=
  SeifertFibration.ofLocalModels (S.isOrientableManifold.of_isOpen hU)
    (Setoid.comap Subtype.val S.fibres) (exists_nhds_restrict S.exists_nhds U hU hUsat)

/-- The fibre of a Seifert fibration through a point is homeomorphic to the circle. -/
theorem SeifertFibration.nonempty_fibre_homeomorph (S : SeifertFibration M) (x : M) :
    Nonempty ({y | S.fibres.r y x} ≃ₜ Circle) :=
  S.isCircle _ (S.fibres.mem_classes x)

/-- The fibres of a Seifert fibration are compact. -/
theorem SeifertFibration.isCompact_fibre (S : SeifertFibration M) (x : M) :
    IsCompact {y | S.fibres.r y x} := by
  obtain ⟨g⟩ := S.nonempty_fibre_homeomorph x
  have : CompactSpace {y | S.fibres.r y x} := g.symm.compactSpace
  exact isCompact_iff_compactSpace.mpr this

/-- A Seifert fibred space is Hausdorff. -/
theorem SeifertFibration.t2Space (S : SeifertFibration M) : T2Space M :=
  S.isOrientableManifold.t2Space

/-- The fibres of a Seifert fibration are closed. -/
theorem SeifertFibration.isClosed_fibre (S : SeifertFibration M) (x : M) :
    IsClosed {y | S.fibres.r y x} :=
  have := S.t2Space
  (S.isCompact_fibre x).isClosed

/-- The fibres of a Seifert fibration are connected. -/
theorem SeifertFibration.isConnected_fibre (S : SeifertFibration M) (x : M) :
    IsConnected {y | S.fibres.r y x} := by
  obtain ⟨g⟩ := S.nonempty_fibre_homeomorph x
  have : ConnectedSpace {y | S.fibres.r y x} := g.symm.surjective.connectedSpace g.symm.continuous
  exact isConnected_iff_connectedSpace.mpr this

/-- Every point of a Seifert fibred space has a neighbourhood homeomorphic to the solid torus
`D² × S¹`. -/
theorem SeifertFibration.exists_nhds_homeomorph_solidTorus (S : SeifertFibration M) (x : M) :
    ∃ N ∈ 𝓝 x, Nonempty (N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle) := by
  obtain ⟨N, p, q, e, hN, -⟩ := S.exists_nhds x
  exact ⟨N, mem_nhdsSet_iff_forall.mp hN x (S.fibres.refl x), ⟨e⟩⟩

/-- The complement of a closed union of fibres of a Seifert fibration, as a subspace, has a
Seifert fibration by the remaining fibres. -/
noncomputable def SeifertFibration.restrictCompl (S : SeifertFibration M) (A : Set M)
    (hA : IsClosed A) (hAsat : ∀ a ∈ A, ∀ b, S.fibres.r a b → b ∈ A) :
    SeifertFibration ↥(Aᶜ) :=
  S.restrict Aᶜ hA.isOpen_compl fun _ ha b hab hb => ha (hAsat b hb _ (S.fibres.symm hab))

/-- The complement of a fibre of a Seifert fibration, as a subspace, admits a Seifert
fibration. -/
theorem SeifertFibration.nonempty_compl_fibre (S : SeifertFibration M) (x : M) :
    Nonempty (SeifertFibration ↥({y | S.fibres.r y x}ᶜ)) :=
  ⟨S.restrictCompl _ (S.isClosed_fibre x) fun _ ha _ hab =>
    S.fibres.trans (S.fibres.symm hab) ha⟩

end Manifold3
