import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Letters
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.QuantumSector
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SummandEmbedding
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.BraidingBaseChange

/-!
# The quantum sector in a coloured sum of families

Let families of simples be given at weights, a braiding over the regular parameters and one at a
complex value of the parameter. Then the sector of a sum of simples at that value sits in the
letters on the extension of the coloured sum with a fixed first factor, with the braiding of the
neighbouring factors as the exchanges of the middle places, if the full twist acts on coloured
singular vectors by scalars that separate the weights.

## Main results

* `Canon.WeightRepresentation.exists_quantum_sector_colourSum`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Canon.WeightRepresentation

universe u

variable {I : Type} {D : CartanDatum I} {A : Type u} [CommRing A] {qA : Aˣ} {k : Type u} [Field k]
  [Algebra A k]

/-- Extension of scalars keeps a transport. -/
theorem mapBaseChange_eqToHom {P Q : WeightRepresentation D.weightLattice qA} (h : P = Q) :
    mapBaseChange k (eqToHom h) = eqToHom (congrArg (fun P => P.baseChange k) h) := by
  subst h
  exact mapBaseChange_id k P

variable {R ι : Type} [Fintype R] [DecidableEq R] [Fintype ι] (wt : R → I → ℤ) (l : I → ℤ)
  (P : (I → ℤ) → WeightRepresentation D.weightLattice qA)

/-- The units span the endomorphisms of the extended coloured sum. -/
theorem mem_span_colourUnit (hD : D.IsFiniteType)
    (hZ : ∀ r, ∃ v φ, IsHighest ((P (wt r)).baseChange k) (wt r) v φ)
    (f : (piRep fun r => P (wt r)).baseChange k ⟶ (piRep fun r => P (wt r)).baseChange k) :
    f ∈ Submodule.span k (Set.range fun u => mapBaseChange k (colourUnit P wt u)) :=
  (baseChangeSummands (fun r => P (wt r)) k wt hZ).mem_span_of_units hD
    (baseChangeSummands_sum _ k wt hZ) _
    (fun r s h => ⟨⟨(r, s), h⟩, eqToIso (congrArg (fun w => (P w).baseChange k) h), by
      change mapBaseChange k (piProj _ r ≫ eqToHom (congrArg P h) ≫ piIncl _ s) = _
      rw [mapBaseChange_comp, mapBaseChange_comp]
      exact congrArg (fun x => mapBaseChange k (piProj (fun r => P (wt r)) r) ≫ x ≫
        mapBaseChange k (piIncl (fun r => P (wt r)) s)) (mapBaseChange_eqToHom (congrArg P h))⟩) f

variable {tok : I → R} {emb : ι → R} (hemb : Function.Injective emb)
  {W : WeightRepresentation D.weightLattice (baseParameter k qA)} (SW : Summands W ι)
  (hwt : ∀ a, wt (emb a) = SW.wt a)
  (hsplit : (∀ r s, r ≠ s → ∀ x, (SW.proj r).toLinearMap ((SW.incl s).toLinearMap x) = 0) ∧
    ∀ z, ∑ r, (SW.incl r).toLinearMap ((SW.proj r).toLinearMap z) = z)
  (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → baseParameter k qA ^ n ≠ 1)
  (bA : BraidedCategory (WeightRepresentation D.weightLattice qA))
  {κA : (I → ℤ) → (I → ℤ) → Aˣ}
  (hbA : ∀ U U', IsRMatrixBraiding κA (bA.braiding U U').hom)
  (b : BraidedCategory (WeightRepresentation D.weightLattice (baseParameter k qA)))
  (hb : ∀ U U', IsRMatrixBraiding (fun μ ν => baseParameter k (κA μ ν)) (b.braiding U U').hom)
  (hZ : ∀ r, ∃ v φ, IsHighest ((P (wt r)).baseChange k) (wt r) v φ)
  {v : ((P l).baseChange k).space} {φ : ((P l).baseChange k).space →ₗ[k] k}
  (hL : IsHighest ((P l).baseChange k) l v φ) (htok : ∀ i, wt (tok i) i = 1) {η : List I} {m : ℕ}
  {col : Fin m → I → ℤ} {μ : I → ℤ}
  (hη : μ + (η.map D.weightLattice.root).sum = ∑ i, col i) {N : ℕ}
  (hN : N = η.length + m + η.length)
  (hd : ((piRep fun r => P (wt r)).baseChange k).IsDeep (N + 1) l)
  (hsh : ∀ i ≤ N, ∀ ν, (((piRep fun r => P (wt r)).baseChange k).tensorPower i).weightSpace ν ≠ ⊥ →
    ((piRep fun r => P (wt r)).baseChange k).IsDeep (N + 1) (l + ν))
  {sL : ℕ → Finset (I → ℤ)} {θ : ∀ i, (Fin i → R) → (I → ℤ) → k}
  (hθ : ∀ i ≤ N, ∀ r, Set.InjOn (θ i r) (sL i))
  (hs : ∀ i ≤ N, ∀ ν, singular (((P l).baseChange k).tensor
    (((piRep fun r => P (wt r)).baseChange k).tensorPower i)) (l + ν) ≠ ⊥ → ν ∈ sL i)
  (htw : ∀ i ≤ N, ∀ r ν, ∀ x ∈ singular (((P l).baseChange k).tensor
      (((piRep fun r => P (wt r)).baseChange k).tensorPower i)) (l + ν),
    (prefixTwist (baseChangePair k (bA.braiding (piRep fun c => P (colourWeight l wt c))
          (piRep fun c => P (colourWeight l wt c))).hom) (i + 1) (i + 1)).toLinearMap
        ((prefixIncl (mapBaseChange k (fixedIncl fun c => P (colourWeight l wt c)))
          (mapBaseChange k (movingIncl fun c => P (colourWeight l wt c))) i).toLinearMap
        ((tensorLeftHom _ _ (prefixColour ((fun u => mapBaseChange k (colourUnit P wt u)) ∘
          fun r => (⟨(r, r), rfl⟩ : ColourPair wt)) i r)).toLinearMap x)) =
      θ i r ν • (prefixIncl (mapBaseChange k (fixedIncl fun c => P (colourWeight l wt c)))
          (mapBaseChange k (movingIncl fun c => P (colourWeight l wt c))) i).toLinearMap
        ((tensorLeftHom _ _ (prefixColour ((fun u => mapBaseChange k (colourUnit P wt u)) ∘
          fun r => (⟨(r, r), rfl⟩ : ColourPair wt)) i r)).toLinearMap x))

include hemb hwt hsplit hD hq hbA hb hZ hL htok hη hN hd hsh hθ hs htw

/-- The sector of `W` sits in the letters on the extended coloured sum. -/
theorem exists_quantum_sector_colourSum :
    let f₂ := fun a : TwistLetter N (ColourPair wt) => singularMap (compressedLetter
      (mapBaseChange k (fixedIncl fun c => P (colourWeight l wt c)))
      (mapBaseChange k (movingIncl fun c => P (colourWeight l wt c)))
      (mapBaseChange k (fixedProj fun c => P (colourWeight l wt c)))
      (mapBaseChange k (movingProj fun c => P (colourWeight l wt c)))
      (baseChangePair k (bA.braiding (piRep fun c => P (colourWeight l wt c))
        (piRep fun c => P (colourWeight l wt c))).hom)
      (baseChangePair k (bA.braiding (piRep fun r => P (wt r)) (piRep fun r => P (wt r))).hom)
      (fun u => mapBaseChange k (colourUnit P wt u)) N a)
      (l + ((η.map fun i => wt (tok i)).sum + μ + (η.map fun i => wt (tok i)).sum))
    let e := sectorWord (prefixWord sL θ (FreeAlgebra.ι k TwistLetter.loop)
        (TwistLetter.freePair k N (ColourPair wt))
        (fun r j => TwistLetter.freePlace k N (⟨(r, r), rfl⟩ : ColourPair wt) j))
      (fun r j => TwistLetter.freePlace k N (⟨(r, r), rfl⟩ : ColourPair wt) j)
      wt tok η (Set.range emb) col μ
    ∃ Ψ : SW.colourSector col μ →ₗ[k] singular (((P l).baseChange k).tensor
        (((piRep fun r => P (wt r)).baseChange k).tensorPower N))
        (l + ((η.map fun i => wt (tok i)).sum + μ + (η.map fun i => wt (tok i)).sum)),
      Function.Injective Ψ ∧ IsIdempotentElem (FreeAlgebra.lift k f₂ e) ∧
      LinearMap.range Ψ = LinearMap.range (FreeAlgebra.lift k f₂ e) ∧
      (∀ g : Module.End k (SW.colourSector col μ), ∃ a, ∀ x,
        FreeAlgebra.lift k f₂ a (Ψ x) = Ψ (g x)) ∧
      ∀ (i : ℕ) (p p' : Fin m) (h : p ≠ p'), (p : ℕ) = i → (p' : ℕ) = i + 1 →
        ∀ x : SW.colourSector col μ,
          ∃ hx : pairMap (b.braiding W W).hom.toLinearMap h (x : ⨂[k] _ : Fin m, W.space) ∈
            SW.colourSector col μ,
          FreeAlgebra.lift k f₂ (TwistLetter.freePair k N (ColourPair wt) (η.length + i)) (Ψ x) =
            Ψ ⟨_, hx⟩ := by
  subst hN
  set Z := piRep fun r => P (wt r)
  set Y := piRep fun c => P (colourWeight l wt c)
  have hbY : baseChangePair k (bA.braiding Y Y).hom = (b.braiding (Y.baseChange k) _).hom :=
    (hbA Y Y).baseChange k hD (fun _ => hq) (hb _ _)
  have hbZ : baseChangePair k (bA.braiding Z Z).hom = (b.braiding (Z.baseChange k) _).hom :=
    (hbA Z Z).baseChange k hD (fun _ => hq) (hb _ _)
  obtain ⟨j, p, hjp, -, hjwt⟩ := SW.exists_embedding (baseChangeSummands (fun r => P (wt r)) k wt
      hZ)
    hsplit.2 hsplit.1 (fun r s h x => baseChangeSummands_proj_incl_of_ne _ k wt hZ h x) emb hemb hwt
  have hmap : ∀ {V V' : WeightRepresentation D.weightLattice qA} {f : V ⟶ V'} {g : V' ⟶ V},
      f ≫ g = 𝟙 V → mapBaseChange k f ≫ mapBaseChange k g = 𝟙 _ := fun h => by
    rw [← mapBaseChange_comp, h, mapBaseChange_id]
  have hcL : tensorHom (mapBaseChange k (fixedIncl fun c => P (colourWeight l wt c)))
      (mapBaseChange k (movingIncl fun c => P (colourWeight l wt c))) ≫
        baseChangePair k (bA.braiding Y Y).hom ≫ baseChangePair k (bA.braiding Y Y).hom =
      ((b.braiding ((P l).baseChange k) (Z.baseChange k)).hom ≫
        (b.braiding (Z.baseChange k) ((P l).baseChange k)).hom) ≫
      tensorHom (mapBaseChange k (fixedIncl fun c => P (colourWeight l wt c)))
        (mapBaseChange k (movingIncl fun c => P (colourWeight l wt c))) := by
    rw [hbY, Category.assoc]
    exact (BraidedCategory.braiding_naturality_assoc _ _ _).trans
      (congrArg (_ ≫ ·) (BraidedCategory.braiding_naturality _ _))
  have hcZ : tensorHom (mapBaseChange k (movingIncl fun c => P (colourWeight l wt c)))
      (mapBaseChange k (movingIncl fun c => P (colourWeight l wt c))) ≫
        baseChangePair k (bA.braiding Y Y).hom =
      baseChangePair k (bA.braiding Z Z).hom ≫
        tensorHom (mapBaseChange k (movingIncl fun c => P (colourWeight l wt c)))
          (mapBaseChange k (movingIncl fun c => P (colourWeight l wt c))) := by
    rw [hbY, hbZ]
    exact BraidedCategory.braiding_naturality _ _
  obtain ⟨Ψ, hinj, hidem, hrange, hfull, hp⟩ :=
    (baseChangeSummands (fun r => P (wt r)) k wt hZ).exists_quantum_sector SW hwt
      (Function.LeftInverse.injective (g := p.toLinearMap) fun x =>
        congrArg (fun f => f.toLinearMap x) hjp)
      (fun a ν => by rw [← Submodule.map_comp]; exact hjwt a ν) hD hq
      (fun r s h x => baseChangeSummands_proj_incl_of_ne _ k wt hZ h x)
      (baseChangeSummands_sum _ k wt hZ) (tok := tok) htok hη hL hd hsh
      (hbZ.symm ▸ hb _ _) (cW := (b.braiding W W).hom)
      (hbZ.symm ▸ BraidedCategory.braiding_naturality j j) (hmap (fixedIncl_fixedProj _))
      (hmap (movingIncl_movingProj _)) hcL hcZ
      (gZ := fun u => mapBaseChange k (colourUnit P wt u)) (d := fun r => ⟨(r, r), rfl⟩)
      (fun r => by
        change mapBaseChange k (colourUnit P wt ⟨(r, r), rfl⟩) = _
        rw [colourUnit_self, mapBaseChange_comp]
        rfl)
      (mem_span_colourUnit wt P hD hZ) hθ hs htw
  exact ⟨Ψ, hinj, hidem, hrange, hfull, hp⟩

end Canon.WeightRepresentation

end
