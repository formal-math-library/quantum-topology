/-
Excision passes from the quotients to cyclic central extensions of them.
-/
import Canon.Lemmas.StableMappingClass.Closing.Excision.Central
import Canon.Lemmas.StableMappingClass.Closing.Excision.Holes
import Canon.Lemmas.StableMappingClass.Closing.Shift

/-!
# From the quotients to the extensions

The chains of an extension are those of the quotient in the induced chains, which are made of two
copies of `ℤ` by the sum of coefficients and by counting the generator.  So if one cone against
one cone for each hole is a quasi-isomorphism for the quotients, it is one for the extensions
(`CyclicExt.holesMap_qis`).
-/

noncomputable section

namespace StableMappingClass.Closing

open Finsupp

namespace CyclicExt

variable {X Y Z : CyclicExt}

namespace Hom

/-- The map of induced chains. -/
@[reducible]
def indHom (φ : X.Hom Y) : GHom φ.fF X.ind Y.ind :=
  inducedMap X.proj Y.proj φ.fE φ.fF φ.comm 1 1 (AddMonoidHom.id ℤ) fun _ _ => rfl

/-- The components of the map of induced chains. -/
theorem indHom_apply (φ : X.Hom Y) (x : X.ind.X) (n : ℕ) :
    φ.indHom.hom.f x n = chainMapDeg φ.fE (indMap φ.fF (AddMonoidHom.id ℤ)) n (x n) := rfl

/-- The map preserves the sum. -/
theorem eps_indHom (φ : X.Hom Y) (x : X.ind.X) :
    Y.eps.hom.f (φ.indHom.hom.f x) = X.eps.hom.f x := by
  change Y.coeffSum (φ.indHom.hom.f x 0) = X.coeffSum (x 0)
  rw [indHom_apply, coeffSum_translate]

/-- The map on the kernels of the sums. -/
@[reducible]
def reducedHom (φ : X.Hom Y) : GHom φ.fF X.reduced Y.reduced where
  hom :=
    { f := (φ.indHom.hom.f.comp (AddSubgroup.subtype _)).codRestrict _ fun x =>
        AddMonoidHom.mem_ker.2 ((φ.eps_indHom x.1).trans x.2)
      comm := fun x => Subtype.ext (φ.indHom.hom.comm x.1) }
  equivariant g x := Subtype.ext (φ.indHom.equivariant g x.1)

/-- The map on the top parts. -/
@[reducible]
def topHom (φ : X.Hom Y) : GHom φ.fF X.top Y.top where
  hom :=
    { f := (φ.indHom.hom.f.comp (AddSubgroup.subtype _)).codRestrict _ fun x =>
        (Y.mem_top_iff _).2 ⟨by
          change φ.indHom.hom.f x.1 0 = 0
          rw [indHom_apply, show x.1 0 = 0 from x.2.1, map_zero], by
          change Y.ind.X.d (φ.indHom.hom.f x.1) 0 = 0
          rw [← φ.indHom.hom.comm, indHom_apply, show X.ind.X.d x.1 0 = 0 from x.2.2, map_zero]⟩
      comm := fun x => Subtype.ext (φ.indHom.hom.comm x.1) }
  equivariant g x := Subtype.ext (φ.indHom.equivariant g x.1)

/-- Counting is natural. -/
theorem theta_topHom (φ : X.Hom Y) (x : X.top.X) :
    Y.theta.hom.f (φ.topHom.hom.f x) = X.theta.hom.f x := by
  change Y.count (φ.indHom.hom.f x.1 1) = X.count (x.1 1)
  rw [indHom_apply]
  exact X.count_eq_of_coboundary φ.fE φ.fF _ (X.kerExp_loopElem_map φ) _
    (by rw [← ind_d_apply]; exact x.2.2)

/-- The maps of induced chains compose. -/
theorem indHom_indHom {a : X.Hom Z} {b : X.Hom Y} {c : Y.Hom Z} (hE : c.fE.comp b.fE = a.fE)
    (hF : c.fF.comp b.fF = a.fF) (x : X.ind.X) :
    c.indHom.hom.f (b.indHom.hom.f x) = a.indHom.hom.f x := by
  refine (chains_comp _ _ x).symm.trans (chains_congr hE _ _ (fun v => ?_) x)
  change indMap c.fF (AddMonoidHom.id ℤ) (indMap b.fF (AddMonoidHom.id ℤ) v) = _
  rw [indMap_indMap, ← MonoidHom.coe_comp, hF]
  rfl

end Hom

/-- The sum commutes with the collapse. -/
theorem collapse_indHom (φ : X.Hom Y) (x : Chains X.ind) :
    (collapse Y.proj 1).f (φ.indHom.chains.f x) =
      (trivMap φ.fE).chains.f ((collapse X.proj 1).f x) :=
  collapse_natural X.proj Y.proj φ.fE φ.fF φ.comm 1 1 (AddMonoidHom.id ℤ) (fun _ _ => rfl)
    (modHom ((1 : X.F →* AddMonoid.End ℤ).comp X.proj) ((1 : Y.F →* AddMonoid.End ℤ).comp Y.proj)
      (AddMonoidHom.id ℤ) fun _ _ => rfl) (fun _ => rfl) x

variable {ι : Type} (a : X.Hom Z) (c : Y.Hom Z) (b : ι → X.Hom Y)

/-- **Excision passes to cyclic central extensions.** -/
theorem holesMap_qis (hE : ∀ k, c.fE.comp (b k).fE = a.fE) (hF : ∀ k, c.fF.comp (b k).fF = a.fF)
    (h : Cx.Qis (Cx.holesMap (trivMap a.fF).chains (trivMap c.fF).chains
      (fun k => (trivMap (b k).fF).chains)
      fun k x => chains_triangle _ _ _ (hF k) (fun _ => rfl) x)) :
    Cx.Qis (Cx.holesMap (trivMap a.fE).chains (trivMap c.fE).chains
      (fun k => (trivMap (b k).fE).chains)
      fun k x => chains_triangle _ _ _ (hE k) (fun _ => rfl) x) := by
  have hred : ∀ k x, c.reducedHom.chains.f ((b k).reducedHom.chains.f x) =
      a.reducedHom.chains.f x := fun k x => chains_triangle a.reducedHom (b k).reducedHom
    c.reducedHom (hF k) (fun v => Subtype.ext (Hom.indHom_indHom (hE k) (hF k) v.1)) x
  have htop : ∀ k x, c.topHom.chains.f ((b k).topHom.chains.f x) = a.topHom.chains.f x :=
    fun k x => chains_triangle a.topHom (b k).topHom c.topHom (hF k)
      (fun v => Subtype.ext (Hom.indHom_indHom (hE k) (hF k) v.1)) x
  have hind : ∀ k x, c.indHom.chains.f ((b k).indHom.chains.f x) = a.indHom.chains.f x :=
    fun k x => chains_triangle a.indHom (b k).indHom c.indHom (hF k)
      (Hom.indHom_indHom (hE k) (hF k)) x
  have theta : ∀ {U V : CyclicExt} (φ : U.Hom V) (u : Chains U.top),
      (trivMap φ.fF).chains.f (U.theta.chains.f u) = V.theta.chains.f (φ.topHom.chains.f u) :=
    fun {U V} φ u => chains_square U.theta (trivMap φ.fF) φ.topHom V.theta
      (MonoidHom.ext fun _ => rfl) (fun v => (φ.theta_topHom v).symm) u
  have incl : ∀ {U V : CyclicExt} (φ : U.Hom V) (u : Chains U.top),
      φ.reducedHom.chains.f (U.topIncl.chains.f u) = V.topIncl.chains.f (φ.topHom.chains.f u) :=
    fun {U V} φ u => chains_square U.topIncl φ.reducedHom φ.topHom V.topIncl
      (MonoidHom.ext fun _ => rfl) (fun _ => rfl) u
  have sub : ∀ {U V : CyclicExt} (φ : U.Hom V) (u : Chains U.reduced),
      φ.indHom.chains.f (U.reducedIncl.chains.f u) =
        V.reducedIncl.chains.f (φ.reducedHom.chains.f u) :=
    fun {U V} φ u => chains_square U.reducedIncl φ.indHom φ.reducedHom V.reducedIncl
      (MonoidHom.ext fun _ => rfl) (fun _ => rfl) u
  have sum : ∀ {U V : CyclicExt} (φ : U.Hom V) (u : Chains U.ind),
      (trivMap φ.fF).chains.f (U.eps.chains.f u) = V.eps.chains.f (φ.indHom.chains.f u) :=
    fun {U V} φ u => chains_square U.eps (trivMap φ.fF) φ.indHom V.eps
      (MonoidHom.ext fun _ => rfl) (fun v => (φ.eps_indHom v).symm) u
  have qtop : ∀ U : CyclicExt, Cx.Qis U.theta.chains := fun U => U.theta.chains_qis U.theta_qis
  have qincl : ∀ U : CyclicExt, Cx.Qis U.topIncl.chains := fun U =>
    U.topIncl.chains_qis U.topIncl_qis
  have h1 : Cx.Qis (Cx.holesMap a.topHom.chains c.topHom.chains
      (fun k => (b k).topHom.chains) htop) :=
    (Cx.holesMap_qis_iff (theta a) (theta c) (fun k => theta (b k)) (qtop X) (qtop Y) (qtop Z)).2 h
  have h2 : Cx.Qis (Cx.holesMap a.reducedHom.chains c.reducedHom.chains
      (fun k => (b k).reducedHom.chains) hred) :=
    (Cx.holesMap_qis_iff (incl a) (incl c) (fun k => incl (b k))
      (qincl X) (qincl Y) (qincl Z)).1 h1
  have h3 : Cx.Qis (Cx.holesMap a.indHom.chains c.indHom.chains
      (fun k => (b k).indHom.chains) hind) :=
    Cx.holesMap_qis_of_shortExact (shortExact_chains _ _ X.shortExact_reduced)
      (shortExact_chains _ _ Y.shortExact_reduced) (shortExact_chains _ _ Z.shortExact_reduced)
      (sub a) (sum a) (sub c) (sum c) (fun k => sub (b k)) (fun k => sum (b k)) h2 h
  exact (Cx.holesMap_qis_iff (x := collapse X.proj 1) (y := collapse Y.proj 1)
    (z := collapse Z.proj 1) (fun u => (collapse_indHom a u).symm)
    (fun u => (collapse_indHom c u).symm) (fun k u => (collapse_indHom (b k) u).symm)
    (collapse_qis _ _) (collapse_qis _ _) (collapse_qis _ _)).1 h3

end CyclicExt

end StableMappingClass.Closing
