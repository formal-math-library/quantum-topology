/-
Orientations of surfaces relative to the outer parts of their outgoing collars.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Isotopies
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Structures

/-!
# Orientations relative to the outer parts of the collars

The outer parts of the outgoing collars of a family of surfaces do not depend on the parameter.
So orientations can be compared relative to them, and the orientation that a diffeomorphism carries
does not change when it is moved within the collars.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.outerPart`: the outer parts of the outgoing collars.
* `StatementNotions.OpenModuli.SurfaceFamily.CarriesOuter`: a map carries an orientation to another,
  relative to the outer parts.

## Main statements

* `StatementNotions.OpenModuli.SurfaceFamily.carriesOuter_comap`: the members of an oriented family
  are identified by the identity.
* `StatementNotions.OpenModuli.SurfaceFamily.CarriesOuter.carries`
-/

open ChainFactorization Set Topology Function DetCohomology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

attribute [local instance] inhabitedExtendedSimplex

section Shrink

variable {S H : Type u} [TopologicalSpace S] [TopologicalSpace H] [SimplyConnectedSpace H]
  {K : Type*} {a : K → C(H, S)} {E : Set H} {A B : Set S}

/-- The cohomology of a pair does not change when the simply connected pieces of the subspace are
replaced by path connected parts of them. -/
theorem isQuis_relRestrict_id (ha : ∀ k, IsOpenEmbedding (a k))
    (hne : ∀ k l, k ≠ l → ∀ p q, a k p ≠ a l q) (hB : ∀ x, x ∈ B ↔ ∃ k z, a k z = x)
    (hE : IsPathConnected E) (hA : ∀ x, x ∈ A ↔ ∃ k, ∃ z ∈ E, a k z = x)
    (h : MapsTo (ContinuousMap.id S) A B) : (relRestrict (.id S) h).IsQuis := by
  obtain ⟨z₀, hz₀, hz⟩ := hE
  -- a function that is constant on paths in `B` and vanishes on `A` vanishes on `B`
  have key : ∀ m : relFunctions A, (∀ {x y : S} (p : Path x y), (∀ t, p t ∈ B) → m.1 x = m.1 y) →
      ∀ x ∈ B, m.1 x = 0 := fun m hm x hx => by
    obtain ⟨k, z, rfl⟩ := (hB x).1 hx
    rw [← m.2 _ ((hA _).2 ⟨k, z₀, hz₀, rfl⟩)]
    exact (hm ((PathConnectedSpace.somePath z₀ z).map (a k).continuous)
      fun t => (hB _).2 ⟨k, _, rfl⟩).symm
  refine ⟨fun m _ hm => Subtype.ext (show m.1 = 0 from congrArg Subtype.val hm), fun n hn => ?_,
    fun y n hy => ?_, fun n => ?_⟩
  · refine ⟨⟨n.1, key n fun {x y} p _ => ?_⟩, ?_, rfl⟩
    · exact (sub_eq_zero.1 (congrFun (congrFun (congrFun (congrArg Subtype.val hn) x) y) p)).symm
    · exact Subtype.ext (show (relCoboundary A n).1 = 0 from congrArg Subtype.val hn)
  · have hy' : ∀ {x y' : S} (p : Path x y'), y.1 _ _ p = n.1 y' - n.1 x := fun {x y'} p =>
      congrFun (congrFun (congrFun (congrArg Subtype.val hy) x) y') p
    refine ⟨⟨n.1, key n fun {x y'} p hp => ?_⟩, Subtype.ext (funext fun x => funext fun y' =>
      funext fun p => (hy' p).symm)⟩
    have := hy' p
    rw [y.2.eq_zero p hp] at this
    exact (sub_eq_zero.1 this.symm).symm
  · obtain ⟨g, hg₀, hg⟩ := n.2.exists_primitive_iUnion ha hne z₀
    let m : relFunctions A := ⟨g, fun x hx => by
      obtain ⟨k, z, hzE, rfl⟩ := (hA x).1 hx
      obtain ⟨p, hp⟩ := hz hzE
      have h := hg (p.map (a k).continuous) fun t => ⟨k, _, rfl⟩
      rw [hg₀, sub_zero, n.2.eq_zero _ fun t => (hA _).2 ⟨k, _, hp t, rfl⟩] at h
      exact h.symm⟩
    let e := n - relCoboundary A m
    refine ⟨⟨e.1, e.2.trans, e.2.homotopic, fun p hp => ?_⟩, m, (sub_add_cancel n _).symm⟩
    exact sub_eq_zero.2 (hg p fun t => (hB _).1 (hp t))

end Shrink

namespace SurfaceFamily

variable {L : Type u} {α β α' β' : OpenClosedBoundary L} {m n : ℕ} (X : SurfaceFamily α β n)

/-- The outer parts of the outgoing collars, which do not depend on the parameter. -/
def outerPart : Set X.carrier := {x | ∃ k b z, 4 < radius z ∧ X.outgoing k b z = x}

variable {X} in
theorem mem_outerPart (b : ExtendedSimplex n) {x : X.carrier} :
    x ∈ X.outerPart ↔ ∃ k z, 4 < radius z ∧ X.outgoing k b z = x := by
  refine ⟨fun ⟨k, b', z, hz, h⟩ => ⟨k, z, hz, ?_⟩, fun ⟨k, z, hz, h⟩ => ⟨k, b, z, hz, h⟩⟩
  rw [(X.isCollar_outgoing k).eq_of_mem b b' hz, h]

theorem mapsTo_outerPart (b : ExtendedSimplex n) :
    MapsTo (fibreMap b) X.outerPart X.outgoingPart := fun _ hx => by
  obtain ⟨k, z, -, h⟩ := (mem_outerPart b).1 hx
  exact ⟨k, z, h⟩

/-- The cohomology of a family relative to the outgoing collars is that of its members relative to
the outer parts. -/
theorem isQuis_outerPart (b : ExtendedSimplex n) :
    (relRestrict (fibreMap b) (X.mapsTo_outerPart b)).IsQuis := by
  have h : MapsTo (ContinuousMap.id X.carrier) X.outerPart (X.outgoingFibre b) :=
    fun _ hx => X.mapsTo_outerPart b hx
  have hE : IsPathConnected {z : halfAnnulus | 4 < radius z} := by
    convert (isSimplyConnected_between (by norm_num : (1 : ℝ) ≤ 4) (by norm_num)
      le_rfl).isPathConnected using 1
    exact ext fun z => ⟨fun hz => ⟨hz, z.2.2⟩, fun hz => hz.1⟩
  refine (X.isQuis_fibreMap b).comp (isQuis_relRestrict_id
    (a := fun k => ⟨X.outgoing k b,
      ((X.isCollar_outgoing k).isEmbeddingFamily.isOpenEmbedding b).continuous⟩)
    (fun k => (X.isCollar_outgoing k).isEmbeddingFamily.isOpenEmbedding b)
    (fun k l hkl => X.outgoing_ne k l hkl b) (fun _ => .rfl) hE (fun _ => mem_outerPart b) h)

/-- An orientation of a surface relative to the outer parts of the outgoing collars. -/
def outerOrientation {X : SurfaceFamily α β 0} (o : X.Orientation) :
    OpenModuli.Orientation (relCoboundary X.outerPart) :=
  o.map (X.isQuis_outerPart default)

theorem outerOrientation_injective {X : SurfaceFamily α β 0} :
    Injective (outerOrientation (X := X)) :=
  Orientation.map_injective _

/-- All members of a family give the same orientation of a pair. -/
theorem map_fibreMap_eq {S : Type} [TopologicalSpace S] {A : Set S} {X : SurfaceFamily α β n}
    {f g : C(S, ExtendedSimplex n × X.carrier)} {hf : MapsTo f A X.outgoingPart}
    {hg : MapsTo g A X.outgoingPart} (h : (relRestrict f hf).IsQuis)
    (h' : (relRestrict g hg).IsQuis)
    (ψ : C(S, X.carrier)) {b b' : ExtendedSimplex n} (e : ∀ x, f x = (b, ψ x))
    (e' : ∀ x, g x = (b', ψ x)) (hA : ∀ b, ∀ x ∈ A, (b, ψ x) ∈ X.outgoingPart)
    (o : X.Orientation) : o.map h = o.map h' := by
  let p := PathConnectedSpace.somePath b b'
  exact OpenModuli.Orientation.map_eq_of_homotopy (f := f) (g := g)
    { toFun := fun q => (p q.1, ψ q.2)
      map_zero_left := fun x => by simp [e, p]
      map_one_left := fun x => by simp [e', p] }
    (fun t x hx => hA (p t) x hx) h h' o

/-- The map `ψ` of members of `X` and `Y` respects the outer parts of the outgoing collars and
carries the orientation `a` to `b`. -/
def CarriesOuter {X : SurfaceFamily α β 0} {Y : SurfaceFamily α' β' 0}
    (ψ : C(X.carrier, Y.carrier)) (a : X.Orientation) (b : Y.Orientation) : Prop :=
  ∃ (hψ : MapsTo ψ X.outerPart Y.outerPart) (h : (relRestrict ψ hψ).IsQuis),
    (outerOrientation b).map h = outerOrientation a

theorem CarriesOuter.comp {α'' β'' : OpenClosedBoundary L} {X : SurfaceFamily α β 0}
    {Y : SurfaceFamily α' β' 0} {Z : SurfaceFamily α'' β'' 0} {ψ : C(X.carrier, Y.carrier)}
    {χ : C(Y.carrier, Z.carrier)} {a : X.Orientation} {b : Y.Orientation} {c : Z.Orientation}
    (h : CarriesOuter χ b c) (h' : CarriesOuter ψ a b) : CarriesOuter (χ.comp ψ) a c := by
  obtain ⟨hχ, qχ, eχ⟩ := h
  obtain ⟨hψ, qψ, eψ⟩ := h'
  exact ⟨hχ.comp hψ, qχ.comp qψ, by rw [← eψ, ← eχ, Orientation.map_map]; rfl⟩

/-- Inverse maps carry orientations back. -/
theorem CarriesOuter.symm {X : SurfaceFamily α β 0} {Y : SurfaceFamily α' β' 0}
    {ψ : C(X.carrier, Y.carrier)} {χ : C(Y.carrier, X.carrier)} {a : X.Orientation}
    {b : Y.Orientation} (h : CarriesOuter ψ a b) (h₁ : ∀ x, χ (ψ x) = x) (h₂ : ∀ y, ψ (χ y) = y)
    (hχ : MapsTo χ Y.outerPart X.outerPart) : CarriesOuter χ b a := by
  obtain ⟨hψ, q, e⟩ := h
  have e₁ := (relRestrict_comp χ ψ hχ hψ).trans (relRestrict_eq_id (f := χ.comp ψ) h₁ _)
  have e₂ := (relRestrict_comp ψ χ hψ hχ).trans (relRestrict_eq_id (f := ψ.comp χ) h₂ _)
  refine ⟨hχ, isQuis_of_inverse e₁ e₂, ?_⟩
  rw [← e, Orientation.map_map]
  exact Orientation.map_eq_self _ e₂ _

theorem mem_outerPart_comap {X : SurfaceFamily α β n} (θ : Fin (m + 1) → Fin (n + 1))
    {x : X.carrier} : x ∈ (X.comap θ).outerPart ↔ x ∈ X.outerPart :=
  (mem_outerPart (X := X.comap θ) (Classical.arbitrary _)).trans (mem_outerPart (X := X) _).symm

theorem mapsTo_outerPart_comap {X : SurfaceFamily α β n} (θ : Fin (m + 1) → Fin (n + 1))
    (b : ExtendedSimplex n) : MapsTo (fibreMap b) (X.comap θ).outerPart X.outgoingPart :=
  fun _ hx => X.mapsTo_outerPart b ((mem_outerPart_comap θ).1 hx)

theorem outerOrientation_comap {X : SurfaceFamily α β n} (o : X.Orientation)
    (θ : Fin 1 → Fin (n + 1)) :
    ∃ h : (relRestrict _ (X.mapsTo_outerPart_comap θ (ExtendedSimplex.map θ default))).IsQuis,
      outerOrientation (comapOrientation θ o) = o.map h :=
  ⟨(X.isQuis_comapMap θ).comp ((X.comap θ).isQuis_outerPart default),
    Orientation.map_map (X.isQuis_comapMap θ) ((X.comap θ).isQuis_outerPart default) o⟩

/-- The members of an oriented family are identified by the identity. -/
theorem carriesOuter_comap {X : SurfaceFamily α β n} (o : X.Orientation)
    (θ η : Fin 1 → Fin (n + 1)) : CarriesOuter (X := X.comap θ) (Y := X.comap η)
      (ContinuousMap.id X.carrier) (comapOrientation θ o) (comapOrientation η o) := by
  have h : ∀ x, x ∈ (X.comap θ).outerPart ↔ ContinuousMap.id X.carrier x ∈ (X.comap η).outerPart :=
    fun x => (mem_outerPart_comap θ).trans (mem_outerPart_comap η).symm
  have hq := isQuis_relRestrict (f := .id X.carrier) .id surjective_id h
  refine ⟨fun x => (h x).1, hq, ?_⟩
  obtain ⟨h₁, e₁⟩ := outerOrientation_comap o θ
  obtain ⟨h₂, e₂⟩ := outerOrientation_comap o η
  rw [e₁, e₂]
  have key := map_fibreMap_eq (f := (fibreMap (ExtendedSimplex.map η default)).comp (.id X.carrier))
    (g := fibreMap (ExtendedSimplex.map θ default)) (hf := X.mapsTo_outerPart_comap θ _)
    (h₂.comp hq) h₁ (.id X.carrier)
    (fun _ => rfl) (fun _ => rfl)
    (fun b x hx => X.mapsTo_outerPart b ((mem_outerPart_comap θ).1 hx)) o
  exact (Orientation.map_map h₂ hq o).trans key

/-- Isomorphisms that carry an orientation carry it relative to the outer parts. -/
theorem Carries.carriesOuter {X Y : SurfaceFamily α β 0}
    {φ : ExtendedSimplex 0 → X.carrier → Y.carrier} (hφ : IsIso X Y φ) {a : X.Orientation}
    {b : Y.Orientation} (h : Carries φ a b) : CarriesOuter ⟨φ default,
      (hφ.isEmbeddingFamily.isOpenEmbedding _).continuous⟩ a b := by
  let b₀ : ExtendedSimplex 0 := default
  have h' : ∀ x, x ∈ X.outerPart ↔ φ b₀ x ∈ Y.outerPart := fun x => by
    rw [mem_outerPart b₀, mem_outerPart b₀]
    refine exists_congr fun k => exists_congr fun z => and_congr_right fun _ => ?_
    rw [← hφ.outgoing, (hφ.injective b₀).eq_iff]
  have hq := isQuis_relRestrict (f := ⟨φ b₀, (hφ.isEmbeddingFamily.isOpenEmbedding b₀).continuous⟩)
    (hφ.isEmbeddingFamily.isOpenEmbedding b₀) (hφ.surjective b₀) h'
  refine ⟨fun x => (h' x).1, hq, ?_⟩
  rw [hφ.isPairIso.carries_iff] at h
  rw [← h, outerOrientation, outerOrientation, Orientation.map_map, Orientation.map_map]
  rfl

/-- A pair isomorphism that is homotopic to a map carries the same orientation. -/
theorem CarriesOuter.carries {X Y : SurfaceFamily α β 0}
    {φ : ExtendedSimplex 0 → X.carrier → Y.carrier} (hφ : IsPairIso φ) {ψ : C(X.carrier, Y.carrier)}
    {a : X.Orientation} {b : Y.Orientation} (h : CarriesOuter ψ a b)
    (F : C(unitInterval × X.carrier, Y.carrier)) (h₀ : ∀ x, F (0, x) = ψ x)
    (h₁ : ∀ x, F (1, x) = φ default x)
    (hF : ∀ t, ∀ x ∈ X.outerPart, (default, F (t, x)) ∈ Y.outgoingPart) :
    Carries φ a b := by
  obtain ⟨hψ, hq, h⟩ := h
  rw [hφ.carries_iff]
  refine outerOrientation_injective ?_
  rw [← h, outerOrientation, outerOrientation, Orientation.map_map, Orientation.map_map]
  symm
  exact OpenModuli.Orientation.map_eq_of_homotopy (f := (fibreMap default).comp ψ)
    (g := (totalMap hφ.isEmbeddingFamily).comp (fibreMap default))
    { toFun := fun q => (default, F q)
      map_zero_left := fun x => Prod.ext rfl (h₀ x)
      map_one_left := fun x => Prod.ext rfl (h₁ x) } hF (hf := (Y.mapsTo_outerPart _).comp hψ)
    (hg := hφ.mapsTo.comp (X.mapsTo_outerPart _)) _ _ b

end SurfaceFamily

end StatementNotions.OpenModuli
