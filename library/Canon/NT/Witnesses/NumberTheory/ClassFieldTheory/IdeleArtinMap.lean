import Canon.NumberTheory.ClassFieldTheory.IdeleArtinMap

noncomputable section

open NumberField IsDedekindDomain

attribute [local instance] HeightOneSpectrum.adicCompletionValuativeRel

namespace NT.Witnesses.NumberTheory.ClassFieldTheory.IdeleArtinMap

/-- A global Artin map of `ℚ` yields a local Artin map of `ℚ_p` at every prime `p`. So a model
of `GlobalArtinMap ℚ` needs local class field theory for every `ℚ_p` first. -/
theorem nonempty_localArtinMap_of_rat (ψ : IdeleGroup.GlobalArtinMap ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) [IsNonarchimedeanLocalField (v.adicCompletion ℚ)] :
    Nonempty (IsNonarchimedeanLocalField.LocalArtinMap (v.adicCompletion ℚ)
      (SeparableClosure (v.adicCompletion ℚ))) :=
  ⟨ψ.localArtinMap v⟩

end NT.Witnesses.NumberTheory.ClassFieldTheory.IdeleArtinMap

end
