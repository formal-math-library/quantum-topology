import Canon.Lemmas.AffineGroup.Torsor.Trivial
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Along

/-!
# Sections of the torsor of a Levi subgroup

Let `P → M` be a retraction of affine groups.  For a torsor `E` under `P` with induced torsor `V`
under `M`, the equivariant sections `V → E` differ by the maps from `V` to the kernel of `P → M`
that are equivariant for conjugation by `M`: the twisted points of `V`.

## Main definitions

* `HopfAlgebra.Points.comap`: the map on points of a map of groups.
* `LanglandsSpectral.twistedPoints`: the twisted points of a torsor under `M`.
* `LanglandsSpectral.HomAlong.move`: a section moved by a twisted point.

## Main results

* `LanglandsSpectral.HomAlong.existsUnique_move_eq`: twisted points act simply transitively.
-/

noncomputable section

universe u

open WithConv TensorProduct HopfAlgebra

namespace HopfAlgebra.Points

variable {k H H' : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Composition with a map of Hopf algebras, on points. -/
def comap (π : H →ₐc[k] H') : Points k H' R →* Points k H R :=
  Units.map
    { toFun f := toConv (f.ofConv.comp (π : H →ₐ[k] H'))
      map_one' := WithConv.ext (AlgHom.ext fun a ↦
        congrArg (algebraMap k R) (CoalgHomClass.counit_comp_apply π a))
      map_mul' f g := WithConv.ext (AlgHom.convMul_comp_bialgHom_distrib f g π) }

/-- The values of the image of a point. -/
@[simp]
theorem coe_comap (π : H →ₐc[k] H') (g : Points k H' R) :
    (comap π g : WithConv (H →ₐ[k] R)) =
      toConv ((g : WithConv (H' →ₐ[k] R)).ofConv.comp (π : H →ₐ[k] H')) :=
  rfl

/-- The map on points is natural. -/
theorem pointsMap_comap (π : H →ₐc[k] H') (φ : R →ₐ[k] S) (g : Points k H' R) :
    pointsMap k H φ (comap π g) = comap π (pointsMap k H' φ g) :=
  rfl

end HopfAlgebra.Points

namespace HopfAlgebra.AffineTorsor

variable {k H A B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] (E : AffineTorsor k H A)

/-- The action of a point of the group on a point of a torsor. -/
def act (x : E.A →ₐ[k] B) (g : Points k H B) : E.A →ₐ[k] B :=
  E.isAlgebraCoaction.act x g

theorem act_one (x : E.A →ₐ[k] B) : E.act x 1 = x :=
  E.isAlgebraCoaction.act_one x

theorem act_mul (x : E.A →ₐ[k] B) (g g' : Points k H B) :
    E.act x (g * g') = E.act (E.act x g) g' :=
  (E.isAlgebraCoaction.act_act x _ _).symm

theorem comp_act (φ : B →ₐ[k] B') (x : E.A →ₐ[k] B) (g : Points k H B) :
    φ.comp (E.act x g) = E.act (φ.comp x) (pointsMap k H φ g) :=
  E.isAlgebraCoaction.comp_act φ x _

theorem act_algebraMap (x : E.A →ₐ[k] B) (g : Points k H B) (a : A) :
    E.act x g (algebraMap A E.A a) = x (algebraMap A E.A a) :=
  E.isAlgebraCoaction.act_apply_of_mem_invariants x _ (E.isTorsor.isInvariantOver a)

/-- Two points of a torsor over one point of the base differ by one point of the group. -/
theorem existsUnique_act_eq (x y : E.A →ₐ[k] B)
    (h : ∀ a, x (algebraMap A E.A a) = y (algebraMap A E.A a)) :
    ∃! g : Points k H B, E.act x g = y := by
  obtain ⟨g, hg, hu⟩ := E.isTorsor.existsUnique_act_eq x y h
  exact ⟨Points.ofAlgHom k H g.ofConv, hg, fun g' hg' ↦ Units.ext (hu _ hg')⟩

end HopfAlgebra.AffineTorsor

namespace LanglandsSpectral

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- A map of torsors along a map of groups, on points. -/
theorem HomAlong.act_comp {π : H →ₐc[k] L} {A' : Type u} [CommRing A'] [Algebra k A']
    {ψ : A →ₐ[k] A'} {E : AffineTorsor k H A} {V : AffineTorsor k L A'} (f : HomAlong π ψ E V)
    (x : V.A →ₐ[k] B) (t : Points k L B) :
    (V.act x t).comp f.toAlgHom = E.act (x.comp f.toAlgHom) (Points.comap π t) := by
  refine AlgHom.ext fun a ↦ ?_
  rw [AlgHom.comp_apply, AffineTorsor.act, AffineTorsor.act,
    RightComodule.IsAlgebraCoaction.act_apply, RightComodule.IsAlgebraCoaction.act_apply,
    f.coact_apply, ← AlgHom.comp_apply]
  exact DFunLike.congr_fun (Algebra.TensorProduct.ext' fun x c ↦ by simp) _

variable (i : H →ₐc[k] L) (r : L →ₐc[k] H)

/-- The maps from a torsor under `M` to the kernel of `P → M` that are equivariant for conjugation
by `M`, as points of `P` with values in the functions on the torsor. -/
def twistedPoints (V : AffineTorsor k L A) : Subgroup (Points k H V.A) where
  carrier := {g | Points.comap r g = 1 ∧
    ∀ (B : Type u) [CommRing B] [Algebra k B] (x : V.A →ₐ[k] B) (t : Points k L B),
      Points.comap i t * pointsMap k H (V.act x t) g = pointsMap k H x g * Points.comap i t}
  one_mem' := ⟨map_one _, fun B _ _ x t ↦ by simp only [map_one, one_mul, mul_one]⟩
  mul_mem' {g g'} hg hg' := ⟨by rw [map_mul, hg.1, hg'.1, one_mul], fun B _ _ x t ↦ by
    rw [map_mul, map_mul, ← mul_assoc, hg.2, mul_assoc, hg'.2, mul_assoc]⟩
  inv_mem' {g} hg := ⟨by rw [map_inv, hg.1, inv_one], fun B _ _ x t ↦ by
    rw [map_inv, map_inv, mul_inv_eq_iff_eq_mul, mul_assoc, hg.2, inv_mul_cancel_left]⟩

variable {i r} {V : AffineTorsor k L A} {E : AffineTorsor k H A}

/-- The section of a torsor moved by a twisted point. -/
def HomAlong.move (σ : HomAlong i (AlgHom.id k A) E V) (g : twistedPoints i r V) :
    HomAlong i (AlgHom.id k A) E V where
  toAlgHom := E.act σ.toAlgHom g
  coact_apply a := by
    let x : V.A →ₐ[k] V.A ⊗[k] L := Algebra.TensorProduct.includeLeft
    let t : Points k L (V.A ⊗[k] L) := Points.ofAlgHom k L Algebra.TensorProduct.includeRight
    have h : (V.act x t).comp (E.act σ.toAlgHom g) =
        E.act (x.comp (E.act σ.toAlgHom g)) (Points.comap i t) := by
      rw [E.comp_act, E.comp_act, σ.act_comp, ← E.act_mul, ← E.act_mul, g.2.2]
    refine (DFunLike.congr_fun V.isAlgebraCoaction.algHom_eq_act _).trans
      ((DFunLike.congr_fun h a).trans ((E.isAlgebraCoaction.act_apply _ _ a).trans ?_))
    exact DFunLike.congr_fun (Algebra.TensorProduct.ext' fun y c ↦ by simp [x, t]) _
  map_algebraMap a := (E.act_algebraMap _ _ a).trans (σ.map_algebraMap a)

/-- The moved section on functions. -/
@[simp]
theorem HomAlong.move_toAlgHom (σ : HomAlong i (AlgHom.id k A) E V) (g : twistedPoints i r V) :
    (σ.move g).toAlgHom = E.act σ.toAlgHom g :=
  rfl

variable (h : HomAlong r (AlgHom.id k A) V E)

/-- A moved section is a section. -/
theorem HomAlong.move_comp {σ : HomAlong i (AlgHom.id k A) E V}
    (hσ : σ.toAlgHom.comp h.toAlgHom = AlgHom.id k V.A) (g : twistedPoints i r V) :
    (σ.move g).toAlgHom.comp h.toAlgHom = AlgHom.id k V.A := by
  rw [move_toAlgHom, h.act_comp, g.2.1, V.act_one, hσ]

/-- **Two sections differ by one twisted point.** -/
theorem HomAlong.existsUnique_move_eq {σ σ' : HomAlong i (AlgHom.id k A) E V}
    (hσ : σ.toAlgHom.comp h.toAlgHom = AlgHom.id k V.A)
    (hσ' : σ'.toAlgHom.comp h.toAlgHom = AlgHom.id k V.A) :
    ∃! g : twistedPoints i r V, σ.move g = σ' := by
  obtain ⟨g, hg, hu⟩ := E.existsUnique_act_eq σ.toAlgHom σ'.toAlgHom fun a ↦
    (σ.map_algebraMap a).trans (σ'.map_algebraMap a).symm
  refine ⟨⟨g, ?_, fun B _ _ x t ↦ ?_⟩, HomAlong.ext hg, fun g' hg' ↦
    Subtype.ext (hu _ (congrArg HomAlong.toAlgHom hg'))⟩
  · refine (V.existsUnique_act_eq (AlgHom.id k V.A) (AlgHom.id k V.A) fun _ ↦ rfl).unique ?_
      (V.act_one _)
    refine (congrArg (V.act · _) hσ.symm).trans ?_
    rw [← h.act_comp, hg, hσ']
  · refine (E.existsUnique_act_eq (x.comp σ.toAlgHom) ((V.act x t).comp σ'.toAlgHom)
      fun a ↦ ?_).unique ?_ ?_
    · simp [σ.map_algebraMap, σ'.map_algebraMap, V.act_algebraMap]
    · rw [E.act_mul, ← σ.act_comp, ← E.comp_act, hg]
    · rw [E.act_mul, ← E.comp_act, hg, σ'.act_comp]

/-- Twisted points are moved by maps of torsors. -/
def mapTwisted {A' : Type u} [CommRing A'] [Algebra k A'] {ψ : A →ₐ[k] A'}
    {V' : AffineTorsor k L A'} (φ : AffineTorsor.Hom ψ V V') :
    twistedPoints i r V →* twistedPoints i r V' :=
  ((pointsMap k H φ.toAlgHom).comp (twistedPoints i r V).subtype).codRestrict _ fun g ↦ by
    refine ⟨?_, fun B _ _ x t ↦ ?_⟩
    · rw [MonoidHom.comp_apply, Subgroup.subtype_apply, ← Points.pointsMap_comap, g.2.1, map_one]
    · have e : (V'.act x t).comp φ.toAlgHom = V.act (x.comp φ.toAlgHom) t :=
        V.isAlgebraCoaction.act_comp_of_isEquivariant V'.isAlgebraCoaction φ.isEquivariant x _
      rw [MonoidHom.comp_apply, Subgroup.subtype_apply, pointsMap_pointsMap_apply,
        pointsMap_pointsMap_apply, e, g.2.2]

/-- The image of a twisted point. -/
@[simp]
theorem coe_mapTwisted {A' : Type u} [CommRing A'] [Algebra k A'] {ψ : A →ₐ[k] A'}
    {V' : AffineTorsor k L A'} (φ : AffineTorsor.Hom ψ V V') (g : twistedPoints i r V) :
    (mapTwisted φ g : Points k H V'.A) = pointsMap k H φ.toAlgHom g :=
  rfl

end LanglandsSpectral
